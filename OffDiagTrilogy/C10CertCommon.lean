module

public import Mathlib

@[expose] public section

/-!
# Stock Lean 4.33.1 Common Infrastructure for `C_{10}` Certificates A–E (`558`-Node Architecture)

- `20` minimal regular-for-expansion bipartite seeds (`minRegs_verified`, covering all `1,826` regular supergraphs)
- `58` bipartite non-regular + `480` non-bipartite exceptional canonical graphs (`lookupExc`, depth-10 tree)
- `O(1)` GMP bitset `incompBits` for compatibility witnesses -> ZERO `native_decide`, ZERO `sorry`!
-/

namespace R3C9C10Cert
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def chords : List (Nat × Nat) := [(0,3), (0,4), (0,5), (0,6), (0,7), (1,4), (1,5), (1,6), (1,7), (1,8), (2,5), (2,6), (2,7), (2,8), (2,9), (3,6), (3,7), (3,8), (3,9), (4,7), (4,8), (4,9), (5,8), (5,9), (6,9)]
def evenMask : Nat := 9775434
def dParams : List (Nat × Bool) := [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (3, false), (3, true), (4, false), (4, true), (5, false), (5, true), (6, false), (6, true), (7, false), (7, true), (8, false), (8, true), (9, false), (9, true)]
def lookupDMap : Nat → List Nat
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | 1 => [4,3,2,1,0,24,23,21,18,14,22,20,17,13,9,19,16,12,8,15,11,7,10,6,5]
  | 2 => [5,6,7,8,9,10,11,12,13,14,15,16,17,18,0,19,20,21,1,22,23,2,24,3,4]
  | 3 => [9,8,7,6,5,4,3,2,1,0,24,23,21,18,14,22,20,17,13,19,16,12,15,11,10]
  | 4 => [10,11,12,13,14,15,16,17,18,0,19,20,21,1,5,22,23,2,6,24,3,7,4,8,9]
  | 5 => [14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,24,23,21,18,22,20,17,19,16,15]
  | 6 => [15,16,17,18,0,19,20,21,1,5,22,23,2,6,10,24,3,7,11,4,8,12,9,13,14]
  | 7 => [0,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,24,23,21,22,20,19]
  | 8 => [19,20,21,1,5,22,23,2,6,10,24,3,7,11,15,4,8,12,16,9,13,17,14,18,0]
  | 9 => [5,1,21,20,19,0,18,17,16,15,14,13,12,11,10,9,8,7,6,4,3,2,24,23,22]
  | 10 => [22,23,2,6,10,24,3,7,11,15,4,8,12,16,19,9,13,17,20,14,18,21,0,1,5]
  | 11 => [10,6,2,23,22,5,1,21,20,19,0,18,17,16,15,14,13,12,11,9,8,7,4,3,24]
  | 12 => [24,3,7,11,15,4,8,12,16,19,9,13,17,20,22,14,18,21,23,0,1,2,5,6,10]
  | 13 => [15,11,7,3,24,10,6,2,23,22,5,1,21,20,19,0,18,17,16,14,13,12,9,8,4]
  | 14 => [4,8,12,16,19,9,13,17,20,22,14,18,21,23,24,0,1,2,3,5,6,7,10,11,15]
  | 15 => [19,16,12,8,4,15,11,7,3,24,10,6,2,23,22,5,1,21,20,0,18,17,14,13,9]
  | 16 => [9,13,17,20,22,14,18,21,23,24,0,1,2,3,4,5,6,7,8,10,11,12,15,16,19]
  | 17 => [22,20,17,13,9,19,16,12,8,4,15,11,7,3,24,10,6,2,23,5,1,21,0,18,14]
  | 18 => [14,18,21,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,19,20,22]
  | 19 => [24,23,21,18,14,22,20,17,13,9,19,16,12,8,4,15,11,7,3,10,6,2,5,1,0]
  | _ => []
def s3_4 : List Nat := [71,99,547,85,277,325,113,561,337,785,142,198,170,554,650,226,674,284,396,340,452,568,792,680,904]
def s3_3 : List Nat := [7,35,67,515,21,69,261,49,81,273,529,97,545,321,769,14,70,134,42,138,522,98,162,546,194,642,28,140,268,84,276,196,324,388,56,280,536,168,552,392,648,776,112,560,336,784,224,672,448,896]
def s3_2 : List Nat := [3,5,17,33,65,257,513,6,10,34,66,130,514,12,20,68,132,260,24,40,136,264,520,48,80,272,528,96,160,544,192,320,384,640,768]
def lookupS34_3 (i : Nat) : Nat :=
  if i < 37 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              71
            else
              99
          else
            if i < 3 then
              547
            else
              85
        else
          if i < 6 then
            if i < 5 then
              277
            else
              325
          else
            if i < 7 then
              113
            else
              if i < 8 then
                561
              else
                337
      else
        if i < 13 then
          if i < 11 then
            if i < 10 then
              785
            else
              142
          else
            if i < 12 then
              198
            else
              170
        else
          if i < 15 then
            if i < 14 then
              554
            else
              650
          else
            if i < 16 then
              226
            else
              if i < 17 then
                674
              else
                284
    else
      if i < 27 then
        if i < 22 then
          if i < 20 then
            if i < 19 then
              396
            else
              340
          else
            if i < 21 then
              452
            else
              568
        else
          if i < 24 then
            if i < 23 then
              792
            else
              680
          else
            if i < 25 then
              904
            else
              if i < 26 then
                7
              else
                35
      else
        if i < 32 then
          if i < 29 then
            if i < 28 then
              67
            else
              515
          else
            if i < 30 then
              21
            else
              if i < 31 then
                69
              else
                261
        else
          if i < 34 then
            if i < 33 then
              49
            else
              81
          else
            if i < 35 then
              273
            else
              if i < 36 then
                529
              else
                97
  else
    if i < 56 then
      if i < 46 then
        if i < 41 then
          if i < 39 then
            if i < 38 then
              545
            else
              321
          else
            if i < 40 then
              769
            else
              14
        else
          if i < 43 then
            if i < 42 then
              70
            else
              134
          else
            if i < 44 then
              42
            else
              if i < 45 then
                138
              else
                522
      else
        if i < 51 then
          if i < 48 then
            if i < 47 then
              98
            else
              162
          else
            if i < 49 then
              546
            else
              if i < 50 then
                194
              else
                642
        else
          if i < 53 then
            if i < 52 then
              28
            else
              140
          else
            if i < 54 then
              268
            else
              if i < 55 then
                84
              else
                276
    else
      if i < 65 then
        if i < 60 then
          if i < 58 then
            if i < 57 then
              196
            else
              324
          else
            if i < 59 then
              388
            else
              56
        else
          if i < 62 then
            if i < 61 then
              280
            else
              536
          else
            if i < 63 then
              168
            else
              if i < 64 then
                552
              else
                392
      else
        if i < 70 then
          if i < 67 then
            if i < 66 then
              648
            else
              776
          else
            if i < 68 then
              112
            else
              if i < 69 then
                560
              else
                336
        else
          if i < 72 then
            if i < 71 then
              784
            else
              224
          else
            if i < 73 then
              672
            else
              if i < 74 then
                448
              else
                896

def lookupS33 (i : Nat) : Nat :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            7
          else
            if i < 2 then
              35
            else
              67
        else
          if i < 4 then
            515
          else
            if i < 5 then
              21
            else
              69
      else
        if i < 9 then
          if i < 7 then
            261
          else
            if i < 8 then
              49
            else
              81
        else
          if i < 10 then
            273
          else
            if i < 11 then
              529
            else
              97
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            545
          else
            if i < 14 then
              321
            else
              769
        else
          if i < 16 then
            14
          else
            if i < 17 then
              70
            else
              134
      else
        if i < 21 then
          if i < 19 then
            42
          else
            if i < 20 then
              138
            else
              522
        else
          if i < 23 then
            if i < 22 then
              98
            else
              162
          else
            if i < 24 then
              546
            else
              194
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            642
          else
            if i < 27 then
              28
            else
              140
        else
          if i < 29 then
            268
          else
            if i < 30 then
              84
            else
              276
      else
        if i < 34 then
          if i < 32 then
            196
          else
            if i < 33 then
              324
            else
              388
        else
          if i < 35 then
            56
          else
            if i < 36 then
              280
            else
              536
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            168
          else
            if i < 39 then
              552
            else
              392
        else
          if i < 41 then
            648
          else
            if i < 42 then
              776
            else
              112
      else
        if i < 46 then
          if i < 44 then
            560
          else
            if i < 45 then
              336
            else
              784
        else
          if i < 48 then
            if i < 47 then
              224
            else
              672
          else
            if i < 49 then
              448
            else
              896

def lookupMinReg (i : Nat) : Nat :=
  if i < 10 then
    if i < 5 then
      if i < 2 then
        if i < 1 then
          517
        else
          4101
      else
        if i < 3 then
          4113
        else
          if i < 4 then
            4116
          else
            1540
    else
      if i < 7 then
        if i < 6 then
          145
        else
          32785
      else
        if i < 8 then
          1153
        else
          if i < 9 then
            4225
          else
            4132
  else
    if i < 15 then
      if i < 12 then
        if i < 11 then
          1537
        else
          4228
      else
        if i < 13 then
          131204
        else
          if i < 14 then
            165
          else
            33412
    else
      if i < 17 then
        if i < 16 then
          180
        else
          1172
      else
        if i < 18 then
          561
        else
          if i < 19 then
            16913
          else
            17425

def minRegMasks : Array Nat := #[517,4101,4113,4116,1540,145,32785,1153,4225,4132,1537,4228,131204,165,33412,180,1172,561,16913,17425]
def lookupExc (i : Nat) : Nat :=
  if i < 269 then
    if i < 134 then
      if i < 67 then
        if i < 33 then
          if i < 16 then
            if i < 8 then
              if i < 4 then
                if i < 2 then
                  if i < 1 then
                    0
                  else
                    1
                else
                  if i < 3 then
                    4
                  else
                    5
              else
                if i < 6 then
                  if i < 5 then
                    17
                  else
                    33
                else
                  if i < 7 then
                    129
                  else
                    513
            else
              if i < 12 then
                if i < 10 then
                  if i < 9 then
                    48
                  else
                    36
                else
                  if i < 11 then
                    1040
                  else
                    132
              else
                if i < 14 then
                  if i < 13 then
                    4100
                  else
                    21
                else
                  if i < 15 then
                    37
                  else
                    133
          else
            if i < 24 then
              if i < 20 then
                if i < 18 then
                  if i < 17 then
                    1029
                  else
                    161
                else
                  if i < 19 then
                    148
                  else
                    1044
              else
                if i < 22 then
                  if i < 21 then
                    52
                  else
                    49
                else
                  if i < 23 then
                    529
                  else
                    1041
            else
              if i < 28 then
                if i < 26 then
                  if i < 25 then
                    1057
                  else
                    4129
                else
                  if i < 27 then
                    1072
                  else
                    49156
              else
                if i < 30 then
                  if i < 29 then
                    33284
                  else
                    32816
                else
                  if i < 31 then
                    1168
                  else
                    if i < 32 then
                      53
                    else
                      1045
        else
          if i < 50 then
            if i < 41 then
              if i < 37 then
                if i < 35 then
                  if i < 34 then
                    1061
                  else
                    1188
                else
                  if i < 36 then
                    1076
                  else
                    1200
              else
                if i < 39 then
                  if i < 38 then
                    32944
                  else
                    1073
                else
                  if i < 40 then
                    33328
                  else
                    1584
            else
              if i < 45 then
                if i < 43 then
                  if i < 42 then
                    541712
                  else
                    33840
                else
                  if i < 44 then
                    49668
                  else
                    34320
              else
                if i < 47 then
                  if i < 46 then
                    1077
                  else
                    33456
                else
                  if i < 48 then
                    1712
                  else
                    if i < 49 then
                      545808
                    else
                      33968
          else
            if i < 58 then
              if i < 54 then
                if i < 52 then
                  if i < 51 then
                    34448
                  else
                    542224
                else
                  if i < 53 then
                    34352
                  else
                    573956
              else
                if i < 56 then
                  if i < 55 then
                    546320
                  else
                    34480
                else
                  if i < 57 then
                    574992
                  else
                    579088
            else
              if i < 62 then
                if i < 60 then
                  if i < 59 then
                    2
                  else
                    3
                else
                  if i < 61 then
                    9
                  else
                    257
              else
                if i < 64 then
                  if i < 63 then
                    40
                  else
                    6
                else
                  if i < 65 then
                    10
                  else
                    if i < 66 then
                      66
                    else
                      258
      else
        if i < 100 then
          if i < 83 then
            if i < 75 then
              if i < 71 then
                if i < 69 then
                  if i < 68 then
                    2050
                  else
                    4098
                else
                  if i < 70 then
                    72
                  else
                    7
              else
                if i < 73 then
                  if i < 72 then
                    11
                  else
                    19
                else
                  if i < 74 then
                    35
                  else
                    259
            else
              if i < 79 then
                if i < 77 then
                  if i < 76 then
                    2051
                  else
                    4099
                else
                  if i < 78 then
                    273
                  else
                    274
              else
                if i < 81 then
                  if i < 80 then
                    98
                  else
                    50
                else
                  if i < 82 then
                    42
                  else
                    38
          else
            if i < 91 then
              if i < 87 then
                if i < 85 then
                  if i < 84 then
                    1048
                  else
                    88
                else
                  if i < 86 then
                    56
                  else
                    13
              else
                if i < 89 then
                  if i < 88 then
                    4114
                  else
                    84
                else
                  if i < 90 then
                    41
                  else
                    137
            else
              if i < 95 then
                if i < 93 then
                  if i < 92 then
                    265
                  else
                    1033
                else
                  if i < 94 then
                    2057
                  else
                    289
              else
                if i < 97 then
                  if i < 96 then
                    32777
                  else
                    65545
                else
                  if i < 98 then
                    32786
                  else
                    if i < 99 then
                      2066
                    else
                      82
        else
          if i < 117 then
            if i < 108 then
              if i < 104 then
                if i < 102 then
                  if i < 101 then
                    2065
                  else
                    1064
                else
                  if i < 103 then
                    2177
                  else
                    2305
              else
                if i < 106 then
                  if i < 105 then
                    33026
                  else
                    2562
                else
                  if i < 107 then
                    44
                  else
                    1288
            else
              if i < 112 then
                if i < 110 then
                  if i < 109 then
                    14
                  else
                    70
                else
                  if i < 111 then
                    4102
                  else
                    6146
              else
                if i < 114 then
                  if i < 113 then
                    4354
                  else
                    140
                else
                  if i < 115 then
                    76
                  else
                    if i < 116 then
                      74
                    else
                      266
          else
            if i < 125 then
              if i < 121 then
                if i < 119 then
                  if i < 118 then
                    2058
                  else
                    8202
                else
                  if i < 120 then
                    65546
                  else
                    73732
              else
                if i < 123 then
                  if i < 122 then
                    15
                  else
                    23
                else
                  if i < 124 then
                    39
                  else
                    4103
            else
              if i < 129 then
                if i < 127 then
                  if i < 126 then
                    4369
                  else
                    4370
                else
                  if i < 128 then
                    1604
                  else
                    156
              else
                if i < 131 then
                  if i < 130 then
                    1052
                  else
                    92
                else
                  if i < 132 then
                    60
                  else
                    if i < 133 then
                      27
                    else
                      43
    else
      if i < 201 then
        if i < 167 then
          if i < 150 then
            if i < 142 then
              if i < 138 then
                if i < 136 then
                  if i < 135 then
                    267
                  else
                    2059
                else
                  if i < 137 then
                    32779
                  else
                    65547
              else
                if i < 140 then
                  if i < 139 then
                    282
                  else
                    32794
                else
                  if i < 141 then
                    2074
                  else
                    90
            else
              if i < 146 then
                if i < 144 then
                  if i < 143 then
                    58
                  else
                    51
                else
                  if i < 145 then
                    275
                  else
                    2067
              else
                if i < 148 then
                  if i < 147 then
                    4115
                  else
                    32787
                else
                  if i < 149 then
                    65555
                  else
                    281
          else
            if i < 158 then
              if i < 154 then
                if i < 152 then
                  if i < 151 then
                    32793
                  else
                    2073
                else
                  if i < 153 then
                    153
                  else
                    1049
              else
                if i < 156 then
                  if i < 155 then
                    57
                  else
                    291
                else
                  if i < 157 then
                    4131
                  else
                    1136
            else
              if i < 162 then
                if i < 160 then
                  if i < 159 then
                    1128
                  else
                    4355
                else
                  if i < 161 then
                    33027
                  else
                    65795
              else
                if i < 164 then
                  if i < 163 then
                    65586
                  else
                    65578
                else
                  if i < 165 then
                    8738
                  else
                    if i < 166 then
                      8234
                    else
                      34834
        else
          if i < 184 then
            if i < 175 then
              if i < 171 then
                if i < 169 then
                  if i < 168 then
                    4386
                  else
                    4146
                else
                  if i < 170 then
                    4134
                  else
                    305
              else
                if i < 173 then
                  if i < 172 then
                    2321
                  else
                    33041
                else
                  if i < 174 then
                    306
                  else
                    298
            else
              if i < 179 then
                if i < 177 then
                  if i < 176 then
                    33042
                  else
                    102
                else
                  if i < 178 then
                    106
                  else
                    114
              else
                if i < 181 then
                  if i < 180 then
                    1304
                  else
                    54
                else
                  if i < 182 then
                    32824
                  else
                    if i < 183 then
                      1328
                    else
                      46
          else
            if i < 192 then
              if i < 188 then
                if i < 186 then
                  if i < 185 then
                    1352
                  else
                    1360
                else
                  if i < 187 then
                    116
                  else
                    108
              else
                if i < 190 then
                  if i < 189 then
                    1176
                  else
                    1080
                else
                  if i < 191 then
                    1112
                  else
                    120
            else
              if i < 196 then
                if i < 194 then
                  if i < 193 then
                    45
                  else
                    141
                else
                  if i < 195 then
                    1037
                  else
                    32781
              else
                if i < 198 then
                  if i < 197 then
                    65549
                  else
                    4118
                else
                  if i < 199 then
                    32790
                  else
                    if i < 200 then
                      86
                    else
                      65557
      else
        if i < 235 then
          if i < 218 then
            if i < 209 then
              if i < 205 then
                if i < 203 then
                  if i < 202 then
                    1068
                  else
                    69637
                else
                  if i < 204 then
                    169
                  else
                    6162
              else
                if i < 207 then
                  if i < 206 then
                    172
                  else
                    297
                else
                  if i < 208 then
                    1065
                  else
                    32809
            else
              if i < 213 then
                if i < 211 then
                  if i < 210 then
                    65577
                  else
                    50184
                else
                  if i < 212 then
                    41992
                  else
                    1320
              else
                if i < 215 then
                  if i < 214 then
                    1161
                  else
                    2185
                else
                  if i < 216 then
                    4385
                  else
                    if i < 217 then
                      2313
                    else
                      33033
          else
            if i < 226 then
              if i < 222 then
                if i < 220 then
                  if i < 219 then
                    65801
                  else
                    294930
                else
                  if i < 221 then
                    33064
                  else
                    18441
              else
                if i < 224 then
                  if i < 223 then
                    40970
                  else
                    33034
                else
                  if i < 225 then
                    49161
                  else
                    2578
            else
              if i < 230 then
                if i < 228 then
                  if i < 227 then
                    2193
                  else
                    532520
                else
                  if i < 229 then
                    1416
                  else
                    78
              else
                if i < 232 then
                  if i < 231 then
                    8206
                  else
                    65550
                else
                  if i < 233 then
                    12294
                  else
                    if i < 234 then
                      69638
                    else
                      131212
        else
          if i < 252 then
            if i < 243 then
              if i < 239 then
                if i < 237 then
                  if i < 236 then
                    77828
                  else
                    204
                else
                  if i < 238 then
                    330
                  else
                    2376
              else
                if i < 241 then
                  if i < 240 then
                    65802
                  else
                    10250
                else
                  if i < 242 then
                    31
                  else
                    47
            else
              if i < 247 then
                if i < 245 then
                  if i < 244 then
                    32783
                  else
                    65551
                else
                  if i < 246 then
                    32798
                  else
                    94
              else
                if i < 249 then
                  if i < 248 then
                    62
                  else
                    55
                else
                  if i < 250 then
                    4119
                  else
                    if i < 251 then
                      32791
                    else
                      65559
          else
            if i < 260 then
              if i < 256 then
                if i < 254 then
                  if i < 253 then
                    32797
                  else
                    157
                else
                  if i < 255 then
                    1053
                  else
                    61
              else
                if i < 258 then
                  if i < 257 then
                    4135
                  else
                    1636
                else
                  if i < 259 then
                    1252
                  else
                    1140
            else
              if i < 264 then
                if i < 262 then
                  if i < 261 then
                    1132
                  else
                    1264
                else
                  if i < 263 then
                    69639
                  else
                    132676
              else
                if i < 266 then
                  if i < 265 then
                    131228
                  else
                    4371
                else
                  if i < 267 then
                    4401
                  else
                    if i < 268 then
                      34961
                    else
                      4402
  else
    if i < 403 then
      if i < 336 then
        if i < 302 then
          if i < 285 then
            if i < 277 then
              if i < 273 then
                if i < 271 then
                  if i < 270 then
                    1620
                  else
                    1732
                else
                  if i < 272 then
                    32828
                  else
                    188
              else
                if i < 275 then
                  if i < 274 then
                    220
                  else
                    1180
                else
                  if i < 276 then
                    1084
                  else
                    1116
            else
              if i < 281 then
                if i < 279 then
                  if i < 278 then
                    124
                  else
                    59
                else
                  if i < 280 then
                    283
                  else
                    2075
              else
                if i < 283 then
                  if i < 282 then
                    32795
                  else
                    65563
                else
                  if i < 284 then
                    299
                  else
                    65579
          else
            if i < 293 then
              if i < 289 then
                if i < 287 then
                  if i < 286 then
                    52232
                  else
                    44040
                else
                  if i < 288 then
                    1384
                  else
                    1392
              else
                if i < 291 then
                  if i < 290 then
                    33035
                  else
                    65803
                else
                  if i < 292 then
                    294938
                  else
                    34827
            else
              if i < 297 then
                if i < 295 then
                  if i < 294 then
                    43018
                  else
                    34842
                else
                  if i < 296 then
                    65811
                  else
                    65817
              else
                if i < 299 then
                  if i < 298 then
                    51209
                  else
                    35081
                else
                  if i < 300 then
                    34841
                  else
                    if i < 301 then
                      65818
                    else
                      65842
        else
          if i < 319 then
            if i < 310 then
              if i < 306 then
                if i < 304 then
                  if i < 303 then
                    65594
                  else
                    314
                else
                  if i < 305 then
                    346
                  else
                    33050
              else
                if i < 308 then
                  if i < 307 then
                    122
                  else
                    307
                else
                  if i < 309 then
                    4147
                  else
                    65587
            else
              if i < 314 then
                if i < 312 then
                  if i < 311 then
                    524339
                  else
                    33584
                else
                  if i < 313 then
                    1648
                  else
                    33043
              else
                if i < 316 then
                  if i < 315 then
                    98323
                  else
                    66338
                else
                  if i < 317 then
                    34835
                  else
                    if i < 318 then
                      532522
                    else
                      58376
          else
            if i < 327 then
              if i < 323 then
                if i < 321 then
                  if i < 320 then
                    69651
                  else
                    98325
                else
                  if i < 322 then
                    102405
                  else
                    294931
              else
                if i < 325 then
                  if i < 324 then
                    524593
                  else
                    524345
                else
                  if i < 326 then
                    98329
                  else
                    67609
            else
              if i < 331 then
                if i < 329 then
                  if i < 328 then
                    65593
                  else
                    313
                else
                  if i < 330 then
                    2329
                  else
                    33049
              else
                if i < 333 then
                  if i < 332 then
                    32825
                  else
                    32921
                else
                  if i < 334 then
                    33817
                  else
                    if i < 335 then
                      2201
                    else
                      185
      else
        if i < 369 then
          if i < 352 then
            if i < 344 then
              if i < 340 then
                if i < 338 then
                  if i < 337 then
                    1177
                  else
                    1081
                else
                  if i < 339 then
                    4387
                  else
                    65827
              else
                if i < 342 then
                  if i < 341 then
                    1144
                  else
                    34576
                else
                  if i < 343 then
                    69891
                  else
                    69682
            else
              if i < 348 then
                if i < 346 then
                  if i < 345 then
                    66098
                  else
                    65834
                else
                  if i < 347 then
                    4150
                  else
                    35089
              else
                if i < 350 then
                  if i < 349 then
                    110
                  else
                    118
                else
                  if i < 351 then
                    1432
                  else
                    2392
          else
            if i < 360 then
              if i < 356 then
                if i < 354 then
                  if i < 353 then
                    1368
                  else
                    33080
                else
                  if i < 355 then
                    1336
                  else
                    32952
              else
                if i < 358 then
                  if i < 357 then
                    1456
                  else
                    33848
                else
                  if i < 359 then
                    1480
                  else
                    1488
            else
              if i < 364 then
                if i < 362 then
                  if i < 361 then
                    1208
                  else
                    1240
                else
                  if i < 363 then
                    173
                  else
                    1069
              else
                if i < 366 then
                  if i < 365 then
                    32813
                  else
                    50312
                else
                  if i < 367 then
                    1448
                  else
                    if i < 368 then
                      1165
                    else
                      32909
        else
          if i < 386 then
            if i < 377 then
              if i < 373 then
                if i < 371 then
                  if i < 370 then
                    131213
                  else
                    32937
                else
                  if i < 372 then
                    33192
                  else
                    69653
              else
                if i < 375 then
                  if i < 374 then
                    49289
                  else
                    69654
                else
                  if i < 376 then
                    1193
                  else
                    1196
            else
              if i < 381 then
                if i < 379 then
                  if i < 378 then
                    65833
                  else
                    524585
                else
                  if i < 380 then
                    33833
                  else
                    34088
              else
                if i < 383 then
                  if i < 382 then
                    18569
                  else
                    67849
                else
                  if i < 384 then
                    565258
                  else
                    if i < 385 then
                      2504
                    else
                      131276
          else
            if i < 394 then
              if i < 390 then
                if i < 388 then
                  if i < 387 then
                    1058826
                  else
                    63
                else
                  if i < 389 then
                    32799
                  else
                    65567
              else
                if i < 392 then
                  if i < 391 then
                    52360
                  else
                    1512
                else
                  if i < 393 then
                    1520
                  else
                    69907
            else
              if i < 398 then
                if i < 396 then
                  if i < 395 then
                    51337
                  else
                    34969
                else
                  if i < 397 then
                    69938
                  else
                    126
              else
                if i < 400 then
                  if i < 399 then
                    4151
                  else
                    524343
                else
                  if i < 401 then
                    1764
                  else
                    if i < 402 then
                      33712
                    else
                      1776
    else
      if i < 470 then
        if i < 436 then
          if i < 419 then
            if i < 411 then
              if i < 407 then
                if i < 405 then
                  if i < 404 then
                    69655
                  else
                    163869
                else
                  if i < 406 then
                    131229
                  else
                    98327
              else
                if i < 409 then
                  if i < 408 then
                    528689
                  else
                    524349
                else
                  if i < 410 then
                    98333
                  else
                    32829
            else
              if i < 415 then
                if i < 413 then
                  if i < 412 then
                    32925
                  else
                    33821
                else
                  if i < 414 then
                    189
                  else
                    1181
              else
                if i < 417 then
                  if i < 416 then
                    1085
                  else
                    132708
                else
                  if i < 418 then
                    132324
                  else
                    1652
          else
            if i < 427 then
              if i < 423 then
                if i < 421 then
                  if i < 420 then
                    37680
                  else
                    1260
                else
                  if i < 422 then
                    1268
                  else
                    1148
              else
                if i < 425 then
                  if i < 424 then
                    34704
                  else
                    1272
                else
                  if i < 426 then
                    140868
                  else
                    132804
            else
              if i < 431 then
                if i < 429 then
                  if i < 428 then
                    4403
                  else
                    1748
                else
                  if i < 430 then
                    33852
                  else
                    32956
              else
                if i < 433 then
                  if i < 432 then
                    252
                  else
                    1212
                else
                  if i < 434 then
                    1244
                  else
                    if i < 435 then
                      315
                    else
                      65595
        else
          if i < 453 then
            if i < 444 then
              if i < 440 then
                if i < 438 then
                  if i < 437 then
                    524347
                  else
                    60424
                else
                  if i < 439 then
                    1904
                  else
                    33051
              else
                if i < 442 then
                  if i < 441 then
                    65819
                  else
                    294939
                else
                  if i < 443 then
                    34843
                  else
                    852304
            else
              if i < 448 then
                if i < 446 then
                  if i < 445 then
                    98331
                  else
                    557083
                else
                  if i < 447 then
                    65835
                  else
                    524587
              else
                if i < 450 then
                  if i < 449 then
                    66354
                  else
                    1400
                else
                  if i < 451 then
                    98571
                  else
                    if i < 452 then
                      557323
                    else
                      360474
          else
            if i < 461 then
              if i < 457 then
                if i < 455 then
                  if i < 454 then
                    65843
                  else
                    98579
                else
                  if i < 456 then
                    65849
                  else
                    67865
              else
                if i < 459 then
                  if i < 458 then
                    98585
                  else
                    35097
                else
                  if i < 460 then
                    65850
                  else
                    378
            else
              if i < 465 then
                if i < 463 then
                  if i < 462 then
                    524595
                  else
                    69683
                else
                  if i < 464 then
                    528435
                  else
                    526128
              else
                if i < 467 then
                  if i < 466 then
                    34608
                  else
                    557331
                else
                  if i < 468 then
                    590448
                  else
                    if i < 469 then
                      102421
                    else
                      524601
      else
        if i < 504 then
          if i < 487 then
            if i < 478 then
              if i < 474 then
                if i < 472 then
                  if i < 471 then
                    32953
                  else
                    33849
                else
                  if i < 473 then
                    33945
                  else
                    1209
              else
                if i < 476 then
                  if i < 475 then
                    69923
                  else
                    36624
                else
                  if i < 477 then
                    2520
                  else
                    1496
            else
              if i < 482 then
                if i < 480 then
                  if i < 479 then
                    33208
                  else
                    1464
                else
                  if i < 481 then
                    3416
                  else
                    34104
              else
                if i < 484 then
                  if i < 483 then
                    33976
                  else
                    1197
                else
                  if i < 485 then
                    32941
                  else
                    if i < 486 then
                      33837
                    else
                      34216
          else
            if i < 495 then
              if i < 491 then
                if i < 489 then
                  if i < 488 then
                    163981
                  else
                    524351
                else
                  if i < 490 then
                    2032
                  else
                    98335
              else
                if i < 493 then
                  if i < 492 then
                    557087
                  else
                    1528
                else
                  if i < 494 then
                    69939
                  else
                    528439
            else
              if i < 499 then
                if i < 497 then
                  if i < 496 then
                    132836
                  else
                    529328
                else
                  if i < 498 then
                    530224
                  else
                    526256
              else
                if i < 501 then
                  if i < 500 then
                    1780
                  else
                    37808
                else
                  if i < 502 then
                    34736
                  else
                    if i < 503 then
                      229405
                    else
                      163997
        else
          if i < 521 then
            if i < 512 then
              if i < 508 then
                if i < 506 then
                  if i < 505 then
                    528691
                  else
                    32957
                else
                  if i < 507 then
                    33853
                  else
                    33949
              else
                if i < 510 then
                  if i < 509 then
                    1213
                  else
                    38704
                else
                  if i < 511 then
                    1276
                  else
                    38800
            else
              if i < 516 then
                if i < 514 then
                  if i < 513 then
                    36752
                  else
                    33980
                else
                  if i < 515 then
                    65851
                  else
                    524603
              else
                if i < 518 then
                  if i < 517 then
                    589883
                  else
                    590704
                else
                  if i < 519 then
                    98587
                  else
                    if i < 520 then
                      557339
                    else
                      360475
          else
            if i < 529 then
              if i < 525 then
                if i < 523 then
                  if i < 522 then
                    590131
                  else
                    590123
                else
                  if i < 524 then
                    100633
                  else
                    558896
              else
                if i < 527 then
                  if i < 526 then
                    33977
                  else
                    3544
                else
                  if i < 528 then
                    34232
                  else
                    33965
            else
              if i < 533 then
                if i < 531 then
                  if i < 530 then
                    594227
                  else
                    757781
                else
                  if i < 532 then
                    530352
                  else
                    559024
              else
                if i < 535 then
                  if i < 534 then
                    38832
                  else
                    33981
                else
                  if i < 536 then
                    40848
                  else
                    if i < 537 then
                      590139
                    else
                      563120

def minRegWits : Array (Array (Nat × Nat × Nat × Nat)) := #[
  #[(0,1,5,1193040),(0,1,7,410407984),(0,2,4,144464),(0,2,6,35157584),(0,3,5,3283088),(0,3,7,878082064),(0,4,4,274960),(0,4,6,72775696),(0,5,5,5517840),(0,5,7,1450709552),(0,6,4,423952),(0,6,6,106181136),(0,7,5,7868976),(0,7,7,1985229328),(0,8,4,528944),(0,8,6,141972528),(0,9,5,9966128),(0,9,7,2557891632),(1,2,5,2311425),(1,2,7,587556737),(1,3,4,214273),(1,3,6,50685825),(1,4,5,4522785),(1,4,7,1164413185),(1,5,4,344833),(1,5,6,90671361),(1,6,5,6636289),(1,6,7,1737032481),(1,7,4,484609),(1,7,6,124076801),(1,8,5,8873217),(1,8,7,2271560449),(1,9,4,590625),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,810973202),(2,4,4,274450),(2,4,6,72775698),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,106180626),(2,7,5,7753746),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9965618),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164411139),(3,5,4,327971),(3,5,6,90669315),(3,6,5,6783235),(3,6,7,1737031971),(3,7,4,491779),(3,7,6,124059939),(3,8,5,8873219),(3,8,7,2271543587),(3,9,4,622851),(3,9,6,159868163),(4,5,5,5247540),(4,5,7,1450709044),(4,6,4,413748),(4,6,6,108531764),(4,7,5,7868468),(4,7,7,1984959028),(4,8,4,528436),(4,8,6,141971508),(4,9,5,9965620),(4,9,7,2557890612),(5,6,5,6783237),(5,6,7,1736516357),(5,7,4,491781),(5,7,6,125903621),(5,8,5,8463109),(5,8,7,2298553157),(5,9,4,622853),(5,9,6,159458053),(6,7,5,7868502),(6,7,7,2014457942),(6,8,4,528470),(6,8,6,135409750),(6,9,5,9965654),(6,9,7,2551328854),(7,8,5,8455527),(7,8,7,2166556007),(7,9,4,591207),(7,9,6,159450471),(8,9,5,9450008),(8,9,7,2421436952)],
  #[(0,1,5,1193040),(0,1,7,309744688),(0,2,4,144464),(0,2,6,41309232),(0,3,5,3307088),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1412593808),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7754800),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141972528),(0,9,5,9990672),(0,9,7,2557891632),(1,2,5,2311425),(1,2,7,660947713),(1,3,4,214273),(1,3,6,52913409),(1,4,5,4522785),(1,4,7,1164387073),(1,5,4,344833),(1,5,6,90645249),(1,6,5,6759169),(1,6,7,1730364673),(1,7,4,467713),(1,7,6,124076801),(1,8,5,8856321),(1,8,7,2271560449),(1,9,4,590625),(1,9,6,159851265),(2,3,5,3428370),(2,3,7,877697138),(2,4,4,274450),(2,4,6,70276722),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,106180626),(2,7,5,7753746),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9458738),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164386563),(3,5,4,327971),(3,5,6,90644739),(3,6,5,6758659),(3,6,7,1737031971),(3,7,4,467203),(3,7,6,124059939),(3,8,5,8855811),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,159850755),(4,5,5,5247540),(4,5,7,1450315828),(4,6,4,413748),(4,6,6,108138548),(4,7,5,7475252),(4,7,7,1984959028),(4,8,4,561204),(4,8,6,141692980),(4,9,5,9441844),(4,9,7,2557612084),(5,6,5,6758661),(5,6,7,1730216773),(5,7,4,467205),(5,7,6,119604037),(5,8,5,8855813),(5,8,7,2267087685),(5,9,4,590661),(5,9,6,159850757),(6,7,5,7475286),(6,7,7,1913664598),(6,8,4,561238),(6,8,6,141693014),(6,9,5,9450582),(6,9,7,2557612118),(7,8,5,8978727),(7,8,7,2298823463),(7,9,4,590119),(7,9,6,151339815),(8,9,5,9441912),(8,9,7,2421437048)],
  #[(0,1,5,1210512),(0,1,7,309744688),(0,2,4,161936),(0,2,6,41309232),(0,3,5,3430000),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1412593808),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7754800),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141972528),(0,9,5,9990672),(0,9,7,2557891632),(1,2,5,2590977),(1,2,7,660947713),(1,3,4,206593),(1,3,6,54880001),(1,4,5,4400897),(1,4,7,1164387073),(1,5,4,344833),(1,5,6,90645249),(1,6,5,6759169),(1,6,7,1698899713),(1,7,4,467713),(1,7,6,124076801),(1,8,5,8856321),(1,8,7,2271560449),(1,9,4,624385),(1,9,6,159851265),(2,3,5,3430002),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72773650),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,421906),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,141972530),(2,9,5,9990162),(2,9,7,2423673906),(3,4,5,4548355),(3,4,7,1164386563),(3,5,4,354051),(3,5,6,90644739),(3,6,5,6758659),(3,6,7,1737031971),(3,7,4,467203),(3,7,6,126419235),(3,8,5,8855811),(3,8,7,2298963267),(3,9,4,624387),(3,9,6,159850755),(4,5,5,5664820),(4,5,7,1450315828),(4,6,4,421940),(4,6,6,108138548),(4,7,5,7475252),(4,7,7,2022707764),(4,8,4,553012),(4,8,6,141692980),(4,9,5,9990196),(4,9,7,2557612084),(5,6,5,6751045),(5,6,7,1730216773),(5,7,4,459589),(5,7,6,119604037),(5,8,5,8848197),(5,8,7,2267087685),(5,9,4,590661),(5,9,6,159843141),(6,7,5,7353430),(6,7,7,1913664598),(6,8,4,561270),(6,8,6,141571158),(6,9,5,9450582),(6,9,7,2557490262),(7,8,5,8978727),(7,8,7,2298692967),(7,9,4,590119),(7,9,6,151209319),(8,9,5,9441912),(8,9,7,2419349112)],
  #[(0,1,5,1193040),(0,1,7,305419888),(0,2,4,144464),(0,2,6,36984432),(0,3,5,3307088),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1412593808),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7484496),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141702224),(0,9,5,9990672),(0,9,7,2557621328),(1,2,5,2311425),(1,2,7,591750913),(1,3,4,214273),(1,3,6,52913409),(1,4,5,4400897),(1,4,7,1126655233),(1,5,4,354049),(1,5,6,88286977),(1,6,5,6785281),(1,6,7,1730364673),(1,7,4,484609),(1,7,6,119751937),(1,8,5,8873217),(1,8,7,2267235585),(1,9,4,624385),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,878080018),(2,4,4,282642),(2,4,6,72773650),(2,5,5,5664786),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2022724658),(2,8,4,552978),(2,8,6,141971474),(2,9,5,9990162),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164378403),(3,5,4,327971),(3,5,6,90636579),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,459043),(3,7,6,124059939),(3,8,5,8847651),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,159842595),(4,5,5,5247540),(4,5,7,1450185268),(4,6,4,422452),(4,6,6,105910836),(4,7,5,7344692),(4,7,7,1984959028),(4,8,4,553524),(4,8,6,141562420),(4,9,5,9441844),(4,9,7,2557481524),(5,6,5,6758661),(5,6,7,1728127813),(5,7,4,467205),(5,7,6,117515077),(5,8,5,8855813),(5,8,7,2264998725),(5,9,4,624389),(5,9,6,159850757),(6,7,5,7475286),(6,7,7,1880241238),(6,8,4,553046),(6,8,6,141693014),(6,9,5,9990230),(6,9,7,2557612118),(7,8,5,8978727),(7,8,7,2298823463),(7,9,4,590119),(7,9,6,151339815),(8,9,5,9441912),(8,9,7,2421437048)],
  #[(0,1,5,1193040),(0,1,7,307656848),(0,2,4,144464),(0,2,6,39221264),(0,3,5,3428880),(0,3,7,844527632),(0,4,4,274960),(0,4,6,72775696),(0,5,5,5517840),(0,5,7,1412569232),(0,6,4,414224),(0,6,6,106181136),(0,7,5,7754256),(0,7,7,1985229328),(0,8,4,528976),(0,8,6,141971984),(0,9,5,9966160),(0,9,7,2557891088),(1,2,5,2311425),(1,2,7,627542273),(1,3,4,206081),(1,3,6,52782977),(1,4,5,4400385),(1,4,7,1164413185),(1,5,4,344865),(1,5,6,90671361),(1,6,5,6785281),(1,6,7,1737032993),(1,7,4,484609),(1,7,6,124076833),(1,8,5,8873217),(1,8,7,2298823457),(1,9,4,591137),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,878082066),(2,4,4,282642),(2,4,6,72775698),(2,5,5,5666834),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,1984993298),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9458738),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164411171),(3,5,4,327971),(3,5,6,90669347),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,491811),(3,7,6,124059939),(3,8,5,8978723),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,159450403),(4,5,5,5247540),(4,5,7,1450709556),(4,6,4,414260),(4,6,6,105910836),(4,7,5,7868980),(4,7,7,1984959028),(4,8,4,528948),(4,8,6,143659572),(4,9,5,9441844),(4,9,7,2551206452),(5,6,5,6783237),(5,6,7,1737031973),(5,7,4,491781),(5,7,6,126419237),(5,8,5,8978725),(5,8,7,2298553157),(5,9,4,622853),(5,9,6,151069509),(6,7,5,7868502),(6,7,7,2022707798),(6,8,4,528470),(6,8,6,143659606),(6,9,5,9965654),(6,9,7,2417112150),(7,8,5,8455527),(7,8,7,2298553703),(7,9,4,591207),(7,9,6,159450471),(8,9,5,9458200),(8,9,7,2421436952)],
  #[(0,1,5,1463344),(0,1,7,305419888),(0,2,4,136816),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,840333456),(0,4,4,274960),(0,4,6,72749616),(0,5,5,5517840),(0,5,7,1412568688),(0,6,4,397872),(0,6,6,106181136),(0,7,5,7737904),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141955632),(0,9,5,9991696),(0,9,7,2557874736),(1,2,5,2311521),(1,2,7,591750913),(1,3,4,214369),(1,3,6,54880001),(1,4,5,4548353),(1,4,7,1164413185),(1,5,4,344833),(1,5,6,90671361),(1,6,5,6636289),(1,6,7,1737032481),(1,7,4,493825),(1,7,6,124076801),(1,8,5,8848161),(1,8,7,2271560449),(1,9,4,624385),(1,9,6,159843105),(2,3,5,3429906),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72773650),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,421906),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,143685138),(2,9,5,9990162),(2,9,7,2419349010),(3,4,5,4546819),(3,4,7,1164413187),(3,5,4,352515),(3,5,6,90671363),(3,6,5,6785283),(3,6,7,1737031971),(3,7,4,483587),(3,7,6,126419235),(3,8,5,8872195),(3,8,7,2298962211),(3,9,4,624387),(3,9,6,159867139),(4,5,5,5640244),(4,5,7,1450741812),(4,6,4,397364),(4,6,6,108564532),(4,7,5,7737396),(4,7,7,2022707764),(4,8,4,553012),(4,8,6,141955124),(4,9,5,9990196),(4,9,7,2557874228),(5,6,5,6357829),(5,6,7,1737032517),(5,7,4,459589),(5,7,6,123798341),(5,8,5,8848197),(5,8,7,2271281989),(5,9,4,590661),(5,9,6,159843141),(6,7,5,7901206),(6,7,7,2022715926),(6,8,4,552982),(6,8,6,141570582),(6,9,5,9990166),(6,9,7,2557489686),(7,8,5,8978791),(7,8,7,2298683751),(7,9,4,590183),(7,9,6,151200103),(8,9,5,9442936),(8,9,7,2419201656)],
  #[(0,1,5,1193584),(0,1,7,305419888),(0,2,4,145008),(0,2,6,36984432),(0,3,5,3430000),(0,3,7,878082192),(0,4,4,274960),(0,4,6,72757776),(0,5,5,5517840),(0,5,7,1412855952),(0,6,4,406032),(0,6,6,106181136),(0,7,5,7746064),(0,7,7,1985229328),(0,8,4,554544),(0,8,6,141963792),(0,9,5,9991728),(0,9,7,2557882896),(1,2,5,2320129),(1,2,7,591750913),(1,3,4,222977),(1,3,6,54880001),(1,4,5,4547329),(1,4,7,1130858753),(1,5,4,344833),(1,5,6,88303361),(1,6,5,6636289),(1,6,7,1737032481),(1,7,4,484097),(1,7,6,124076801),(1,8,5,8872705),(1,8,7,2271560449),(1,9,4,624385),(1,9,6,159867649),(2,3,5,3567634),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72757266),(2,5,5,5517330),(2,5,7,1412853778),(2,6,4,405522),(2,6,6,106180626),(2,7,5,7745554),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,141963282),(2,9,5,9990162),(2,9,7,2557882386),(3,4,5,4548355),(3,4,7,1164413187),(3,5,4,354051),(3,5,6,90671363),(3,6,5,6785283),(3,6,7,1737031971),(3,7,4,493827),(3,7,6,126419235),(3,8,5,8847651),(3,8,7,2298963267),(3,9,4,624387),(3,9,6,159842595),(4,5,5,5664820),(4,5,7,1450741812),(4,6,4,421940),(4,6,6,108564532),(4,7,5,7901236),(4,7,7,2022707764),(4,8,4,553012),(4,8,6,141562420),(4,9,5,9990196),(4,9,7,2557481524),(5,6,5,6751045),(5,6,7,1737032517),(5,7,4,459589),(5,7,6,126419781),(5,8,5,8848197),(5,8,7,2264998725),(5,9,4,590661),(5,9,6,159843141),(6,7,5,7901238),(6,7,7,2022707766),(6,8,4,553014),(6,8,6,141562422),(6,9,5,9990198),(6,9,7,2557481526),(7,8,5,8979303),(7,8,7,2298553191),(7,9,4,590695),(7,9,6,151069543),(8,9,5,9451128),(8,9,7,2417112696)],
  #[(0,1,5,1462832),(0,1,7,307656848),(0,2,4,153104),(0,2,6,36984336),(0,3,5,3428880),(0,3,7,840333456),(0,4,4,274960),(0,4,6,70407696),(0,5,5,5517840),(0,5,7,1377204368),(0,6,4,414224),(0,6,6,106181136),(0,7,5,7754256),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141971984),(0,9,5,9991696),(0,9,7,2557891088),(1,2,5,2441985),(1,2,7,627542273),(1,3,4,214305),(1,3,6,50956129),(1,4,5,4530945),(1,4,7,1164413185),(1,5,4,336641),(1,5,6,90671361),(1,6,5,6628097),(1,6,7,1737032481),(1,7,4,493825),(1,7,6,124068609),(1,8,5,8979233),(1,8,7,2271552257),(1,9,4,590625),(1,9,6,151209249),(2,3,5,3429906),(2,3,7,815298066),(2,4,4,274450),(2,4,6,72749106),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,397362),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141955122),(2,9,5,9991698),(2,9,7,2419349010),(3,4,5,4530435),(3,4,7,1164413187),(3,5,4,336131),(3,5,6,90671363),(3,6,5,6627587),(3,6,7,1737031971),(3,7,4,483587),(3,7,6,124068099),(3,8,5,8872195),(3,8,7,2271551747),(3,9,4,590115),(3,9,6,159867139),(4,5,5,5378100),(4,5,7,1450741812),(4,6,4,397364),(4,6,6,106041396),(4,7,5,7737396),(4,7,7,1985089588),(4,8,4,561204),(4,8,6,141955124),(4,9,5,9441844),(4,9,7,2557874228),(5,6,5,6357797),(5,6,7,1737031973),(5,7,4,483621),(5,7,6,126419237),(5,8,5,8978725),(5,8,7,2271281957),(5,9,4,590117),(5,9,6,159867173),(6,7,5,7901206),(6,7,7,2022715926),(6,8,4,561174),(6,8,6,143667734),(6,9,5,9450006),(6,9,7,2419347990),(7,8,5,8978791),(7,8,7,2298683751),(7,9,4,590183),(7,9,6,151200103),(8,9,5,9442936),(8,9,7,2419201656)],
  #[(0,1,5,1471024),(0,1,7,309744688),(0,2,4,161296),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1412593168),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7737904),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141955632),(0,9,5,9990672),(0,9,7,2557874736),(1,2,5,2590977),(1,2,7,660947713),(1,3,4,214369),(1,3,6,52922625),(1,4,5,4548385),(1,4,7,1164387073),(1,5,4,344833),(1,5,6,90645249),(1,6,5,6759169),(1,6,7,1737032481),(1,7,4,467713),(1,7,6,124076801),(1,8,5,8856321),(1,8,7,2271560449),(1,9,4,590625),(1,9,6,159851265),(2,3,5,3429906),(2,3,7,815298066),(2,4,4,274450),(2,4,6,72749106),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,397362),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141955122),(2,9,5,9991698),(2,9,7,2419349010),(3,4,5,4546819),(3,4,7,1164386563),(3,5,4,352515),(3,5,6,90644739),(3,6,5,6758659),(3,6,7,1629980931),(3,7,4,467203),(3,7,6,126419235),(3,8,5,8855811),(3,8,7,2298570531),(3,9,4,590115),(3,9,6,159850755),(4,5,5,5640244),(4,5,7,1450315828),(4,6,4,397364),(4,6,6,108138548),(4,7,5,7475252),(4,7,7,2022707764),(4,8,4,561204),(4,8,6,141692980),(4,9,5,9441844),(4,9,7,2557612084),(5,6,5,6357829),(5,6,7,1730216773),(5,7,4,467781),(5,7,6,119604037),(5,8,5,8979269),(5,8,7,2267087685),(5,9,4,590661),(5,9,6,151069509),(6,7,5,7483414),(6,7,7,2022715926),(6,8,4,561174),(6,8,6,141701142),(6,9,5,9450006),(6,9,7,2557620246),(7,8,5,8978727),(7,8,7,2298683751),(7,9,4,590119),(7,9,6,151200103),(8,9,5,9441912),(8,9,7,2419201656)],
  #[(0,1,5,1193040),(0,1,7,338851408),(0,2,4,144400),(0,2,6,41309200),(0,3,5,3282000),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1450325008),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7484432),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141702160),(0,9,5,9990672),(0,9,7,2557621264),(1,2,5,2311425),(1,2,7,663291201),(1,3,4,214273),(1,3,6,52913409),(1,4,5,4548385),(1,4,7,1126655233),(1,5,4,344865),(1,5,6,90671361),(1,6,5,6785281),(1,6,7,1730364673),(1,7,4,484609),(1,7,6,119751937),(1,8,5,8873217),(1,8,7,2267235585),(1,9,4,624417),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,873485938),(2,4,4,282642),(2,4,6,68179570),(2,5,5,5248050),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2022724626),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9458706),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1090873123),(3,5,4,327971),(3,5,6,84510499),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,467267),(3,7,6,124059939),(3,8,5,8978723),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,151339299),(4,5,5,5665300),(4,5,7,1450741780),(4,6,4,413716),(4,6,6,108564500),(4,7,5,7753748),(4,7,7,1984959028),(4,8,4,561172),(4,8,6,141971476),(4,9,5,9990676),(4,9,7,2557890580),(5,6,5,6758661),(5,6,7,1730363653),(5,7,4,467205),(5,7,6,119750917),(5,8,5,8855813),(5,8,7,2267234565),(5,9,4,590149),(5,9,6,159850757),(6,7,5,7475286),(6,7,7,1916014678),(6,8,4,561238),(6,8,6,141693014),(6,9,5,9442390),(6,9,7,2557612118),(7,8,5,8978727),(7,8,7,2298822951),(7,9,4,590119),(7,9,6,151339303),(8,9,5,9441912),(8,9,7,2421428856)],
  #[(0,1,5,1201200),(0,1,7,410407472),(0,2,4,152624),(0,2,6,39221264),(0,3,5,3428880),(0,3,7,844527632),(0,4,4,274960),(0,4,6,72775696),(0,5,5,5517840),(0,5,7,1450709552),(0,6,4,414224),(0,6,6,106181136),(0,7,5,7754256),(0,7,7,1985229328),(0,8,4,528944),(0,8,6,141971984),(0,9,5,9966128),(0,9,7,2557891088),(1,2,5,2441985),(1,2,7,627542273),(1,3,4,214305),(1,3,6,52782977),(1,4,5,4530945),(1,4,7,1164413185),(1,5,4,336641),(1,5,6,90671361),(1,6,5,6628097),(1,6,7,1737032481),(1,7,4,493825),(1,7,6,124068609),(1,8,5,8979233),(1,8,7,2271552257),(1,9,4,590625),(1,9,6,151209249),(2,3,5,3184658),(2,3,7,878082066),(2,4,4,274450),(2,4,6,72775698),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,423954),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141972530),(2,9,5,9965618),(2,9,7,2557891634),(3,4,5,4530435),(3,4,7,1164411139),(3,5,4,336131),(3,5,6,90669315),(3,6,5,6627587),(3,6,7,1696696579),(3,7,4,491779),(3,7,6,124068099),(3,8,5,8978723),(3,8,7,2271551747),(3,9,4,622851),(3,9,6,159868195),(4,5,5,5378100),(4,5,7,1450709044),(4,6,4,414260),(4,6,6,106041396),(4,7,5,7868468),(4,7,7,1985089588),(4,8,4,528436),(4,8,6,143659572),(4,9,5,9965620),(4,9,7,2557891124),(5,6,5,6783269),(5,6,7,1737031973),(5,7,4,491813),(5,7,6,126419237),(5,8,5,8978725),(5,8,7,2298553157),(5,9,4,590117),(5,9,6,159449893),(6,7,5,7869014),(6,7,7,2022707798),(6,8,4,528982),(6,8,6,143659606),(6,9,5,9441878),(6,9,7,2551198294),(7,8,5,8463719),(7,8,7,2298553703),(7,9,4,590215),(7,9,6,151070055),(8,9,5,9450008),(8,9,7,2419347992)],
  #[(0,1,5,1193040),(0,1,7,376583248),(0,2,4,161296),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,878080528),(0,4,4,274960),(0,4,6,72774160),(0,5,5,5517840),(0,5,7,1412593168),(0,6,4,422416),(0,6,6,106181136),(0,7,5,7484496),(0,7,7,1985229328),(0,8,4,553488),(0,8,6,141702224),(0,9,5,9990672),(0,9,7,2557621328),(1,2,5,2311425),(1,2,7,663291233),(1,3,4,214273),(1,3,6,52913409),(1,4,5,4548385),(1,4,7,1126655233),(1,5,4,344865),(1,5,6,90671361),(1,6,5,6785281),(1,6,7,1730364673),(1,7,4,484609),(1,7,6,119751937),(1,8,5,8873217),(1,8,7,2267235585),(1,9,4,624417),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,877663858),(2,4,4,282642),(2,4,6,72357490),(2,5,5,5248626),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2022725138),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9459218),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1157719843),(3,5,4,327971),(3,5,6,83978019),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,483619),(3,7,6,124059939),(3,8,5,8978723),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,151347491),(4,5,5,5247540),(4,5,7,1343648308),(4,6,4,397876),(4,6,6,105910836),(4,7,5,7737908),(4,7,7,1984959028),(4,8,4,553524),(4,8,6,143659572),(4,9,5,9441844),(4,9,7,2421559860),(5,6,5,6758661),(5,6,7,1629980933),(5,7,4,467205),(5,7,6,123806533),(5,8,5,8855813),(5,8,7,2298553157),(5,9,4,590181),(5,9,6,159850757),(6,7,5,7901206),(6,7,7,1916030998),(6,8,4,561174),(6,8,6,141693014),(6,9,5,9990678),(6,9,7,2421436950),(7,8,5,8978727),(7,8,7,2298831143),(7,9,4,590119),(7,9,6,151347495),(8,9,5,9441912),(8,9,7,2421559928)],
  #[(0,1,5,1193040),(0,1,7,376976464),(0,2,4,144464),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,840333456),(0,4,4,274960),(0,4,6,70809104),(0,5,5,5517840),(0,5,7,1450717712),(0,6,4,424080),(0,6,6,106181136),(0,7,5,7877136),(0,7,7,1985229328),(0,8,4,537104),(0,8,6,137647632),(0,9,5,9974288),(0,9,7,2553566736),(1,2,5,2311425),(1,2,7,596075777),(1,3,4,214273),(1,3,6,59204865),(1,4,5,4425985),(1,4,7,1132946689),(1,5,4,344865),(1,5,6,88312065),(1,6,5,6785281),(1,6,7,1736656129),(1,7,4,484609),(1,7,6,126043393),(1,8,5,8602881),(1,8,7,2298823457),(1,9,4,623393),(1,9,6,159597825),(2,3,5,3428370),(2,3,7,947277842),(2,4,4,282642),(2,4,6,70815762),(2,5,5,5666866),(2,5,7,1412993042),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2016694290),(2,8,4,561170),(2,8,6,137646098),(2,9,5,9459218),(2,9,7,2553565202),(3,4,5,4522275),(3,4,7,1157719939),(3,5,4,327971),(3,5,6,83978115),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,483619),(3,7,6,124059939),(3,8,5,8978723),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,151347491),(4,5,5,5247540),(4,5,7,1343649844),(4,6,4,397876),(4,6,6,105910836),(4,7,5,7737908),(4,7,7,1984959028),(4,8,4,561236),(4,8,6,143659572),(4,9,5,9441844),(4,9,7,2421559860),(5,6,5,6785285),(5,6,7,1736646917),(5,7,4,483589),(5,7,6,126034181),(5,8,5,8593669),(5,8,7,2298553157),(5,9,4,623429),(5,9,6,159588613),(6,7,5,7901206),(6,7,7,2016694294),(6,8,4,561174),(6,8,6,137646102),(6,9,5,9974294),(6,9,7,2553565206),(7,8,5,8978791),(7,8,7,2202337639),(7,9,4,590183),(7,9,6,159588711),(8,9,5,9441848),(8,9,7,2421559864)],
  #[(0,1,5,1463344),(0,1,7,341211280),(0,2,4,144400),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,840333456),(0,4,4,274960),(0,4,6,72749616),(0,5,5,5517840),(0,5,7,1410758800),(0,6,4,414736),(0,6,6,106181136),(0,7,5,7754768),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141972496),(0,9,5,9991696),(0,9,7,2557891600),(1,2,5,2311425),(1,2,7,587827041),(1,3,4,214273),(1,3,6,50956129),(1,4,5,4522785),(1,4,7,1164413185),(1,5,4,344833),(1,5,6,90671361),(1,6,5,6636289),(1,6,7,1737032481),(1,7,4,484609),(1,7,6,124076801),(1,8,5,8873217),(1,8,7,2271560449),(1,9,4,590625),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,815298066),(2,4,4,274450),(2,4,6,70276626),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,106180626),(2,7,5,7753746),(2,7,7,1985228818),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9450514),(2,9,7,2557890578),(3,4,5,4546819),(3,4,7,1097304323),(3,5,4,344323),(3,5,6,90671363),(3,6,5,6635779),(3,6,7,1737031971),(3,7,4,483587),(3,7,6,124076291),(3,8,5,8872195),(3,8,7,2271559939),(3,9,4,590115),(3,9,6,159867139),(4,5,5,5255700),(4,5,7,1450741780),(4,6,4,413716),(4,6,6,108564500),(4,7,5,7753748),(4,7,7,1984967188),(4,8,4,561172),(4,8,6,141971476),(4,9,5,9450004),(4,9,7,2557890580),(5,6,5,6365957),(5,6,7,1737032005),(5,7,4,483589),(5,7,6,123806469),(5,8,5,8872197),(5,8,7,2271290117),(5,9,4,590149),(5,9,6,159867141),(6,7,5,7901206),(6,7,7,2022715926),(6,8,4,561174),(6,8,6,143667734),(6,9,5,9450006),(6,9,7,2421436950),(7,8,5,8978791),(7,8,7,2298683751),(7,9,4,590183),(7,9,6,151200103),(8,9,5,9442936),(8,9,7,2419201656)],
  #[(0,1,5,1193040),(0,1,7,410399824),(0,2,4,144912),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,878082064),(0,4,4,274960),(0,4,6,72757776),(0,5,5,5517840),(0,5,7,1412855824),(0,6,4,406032),(0,6,6,106181136),(0,7,5,7746064),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141963792),(0,9,5,9991696),(0,9,7,2557882896),(1,2,5,2311425),(1,2,7,593987841),(1,3,4,214273),(1,3,6,57116929),(1,4,5,4416769),(1,4,7,1130858753),(1,5,4,344865),(1,5,6,90671361),(1,6,5,6505729),(1,6,7,1665468801),(1,7,4,484609),(1,7,6,123946241),(1,8,5,8873217),(1,8,7,2271429889),(1,9,4,591201),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,913870866),(2,4,4,282642),(2,4,6,70668306),(2,5,5,5518866),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,104091666),(2,7,5,7753746),(2,7,7,1983139858),(2,8,4,561170),(2,8,6,141971474),(2,9,5,9459218),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164411171),(3,5,4,327971),(3,5,6,90669347),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,483619),(3,7,6,124059939),(3,8,5,8978723),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,151347491),(4,5,5,5247540),(4,5,7,1450709556),(4,6,4,397876),(4,6,6,105910836),(4,7,5,7737908),(4,7,7,1984959028),(4,8,4,528948),(4,8,6,143659572),(4,9,5,9441844),(4,9,7,2421559860),(5,6,5,6496517),(5,6,7,1663142149),(5,7,4,483589),(5,7,6,123937029),(5,8,5,8872197),(5,8,7,2271420677),(5,9,4,622853),(5,9,6,159867141),(6,7,5,7901206),(6,7,7,2022707766),(6,8,4,561174),(6,8,6,143659574),(6,9,5,9441846),(6,9,7,2421436950),(7,8,5,8978791),(7,8,7,2298553191),(7,9,4,590183),(7,9,6,151069543),(8,9,5,9459224),(8,9,7,2421436952)],
  #[(0,1,5,1193040),(0,1,7,305419888),(0,2,4,144400),(0,2,6,36984336),(0,3,5,3429904),(0,3,7,840193648),(0,4,4,274960),(0,4,6,70391376),(0,5,5,5517840),(0,5,7,1412568688),(0,6,4,414736),(0,6,6,106181136),(0,7,5,7754768),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141972496),(0,9,5,9991696),(0,9,7,2557891600),(1,2,5,2311425),(1,2,7,591750913),(1,3,4,214273),(1,3,6,54880001),(1,4,5,4548353),(1,4,7,1164413185),(1,5,4,354049),(1,5,6,90671361),(1,6,5,6785281),(1,6,7,1728398113),(1,7,4,484609),(1,7,6,117785377),(1,8,5,8873217),(1,8,7,2265269025),(1,9,4,624385),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,878080018),(2,4,4,282642),(2,4,6,72773650),(2,5,5,5664786),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2022724626),(2,8,4,552978),(2,8,6,141971474),(2,9,5,9990162),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164378403),(3,5,4,327971),(3,5,6,90636579),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,459043),(3,7,6,124059939),(3,8,5,8847651),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,159842595),(4,5,5,5664788),(4,5,7,1450741780),(4,6,4,413716),(4,6,6,108564500),(4,7,5,7753748),(4,7,7,2022725140),(4,8,4,552980),(4,8,6,141971476),(4,9,5,9990164),(4,9,7,2557890580),(5,6,5,6785285),(5,6,7,1737032005),(5,7,4,483589),(5,7,6,126419269),(5,8,5,8872197),(5,8,7,2298962245),(5,9,4,624389),(5,9,6,159867141),(6,7,5,7901206),(6,7,7,1884566038),(6,8,4,552982),(6,8,6,141579286),(6,9,5,9990166),(6,9,7,2421436950),(7,8,5,8978791),(7,8,7,2298823015),(7,9,4,590183),(7,9,6,151339367),(8,9,5,9442936),(8,9,7,2421429880)],
  #[(0,1,5,1193040),(0,1,7,305419888),(0,2,4,153104),(0,2,6,36984336),(0,3,5,3428880),(0,3,7,877794928),(0,4,4,274960),(0,4,6,70407696),(0,5,5,5517840),(0,5,7,1412568688),(0,6,4,414224),(0,6,6,106181136),(0,7,5,7754256),(0,7,7,1985229328),(0,8,4,554512),(0,8,6,141971984),(0,9,5,9991696),(0,9,7,2557891088),(1,2,5,2311425),(1,2,7,591750913),(1,3,4,206081),(1,3,6,52782849),(1,4,5,4400385),(1,4,7,1126524673),(1,5,4,354049),(1,5,6,90671361),(1,6,5,6785281),(1,6,7,1728398113),(1,7,4,484609),(1,7,6,117785377),(1,8,5,8873217),(1,8,7,2265269025),(1,9,4,624385),(1,9,6,159868161),(2,3,5,3428370),(2,3,7,878080018),(2,4,4,282642),(2,4,6,72773650),(2,5,5,5664786),(2,5,7,1450741778),(2,6,4,413714),(2,6,6,108564498),(2,7,5,7753746),(2,7,7,2022725138),(2,8,4,552978),(2,8,6,141971474),(2,9,5,9990162),(2,9,7,2557890578),(3,4,5,4522275),(3,4,7,1164378403),(3,5,4,327971),(3,5,6,90636579),(3,6,5,6619427),(3,6,7,1737031971),(3,7,4,459043),(3,7,6,124059939),(3,8,5,8847651),(3,8,7,2271543587),(3,9,4,590115),(3,9,6,159842595),(4,5,5,5247540),(4,5,7,1450185268),(4,6,4,397876),(4,6,6,105910836),(4,7,5,7344692),(4,7,7,1984959028),(4,8,4,553044),(4,8,6,141562420),(4,9,5,9441844),(4,9,7,2557481524),(5,6,5,6785285),(5,6,7,1737031973),(5,7,4,483589),(5,7,6,126419237),(5,8,5,8872197),(5,8,7,2298962213),(5,9,4,624389),(5,9,6,159867141),(6,7,5,7901206),(6,7,7,1884566038),(6,8,4,552982),(6,8,6,141578774),(6,9,5,9990166),(6,9,7,2421436950),(7,8,5,8978791),(7,8,7,2298814823),(7,9,4,590183),(7,9,6,151331175),(8,9,5,9442936),(8,9,7,2421298808)],
  #[(0,1,5,1332848),(0,1,7,410407984),(0,2,4,144400),(0,2,6,34887280),(0,3,5,3430000),(0,3,7,878082064),(0,4,4,274960),(0,4,6,72775696),(0,5,5,5517840),(0,5,7,1450709552),(0,6,4,414736),(0,6,6,106181136),(0,7,5,7754768),(0,7,7,1985229328),(0,8,4,528944),(0,8,6,141972496),(0,9,5,9966128),(0,9,7,2557891600),(1,2,5,2295681),(1,2,7,591750913),(1,3,4,198529),(1,3,6,54880001),(1,4,5,4548353),(1,4,7,1164413185),(1,5,4,344833),(1,5,6,90671361),(1,6,5,6636289),(1,6,7,1737032481),(1,7,4,493825),(1,7,6,124076801),(1,8,5,8848161),(1,8,7,2271560449),(1,9,4,624385),(1,9,6,159843105),(2,3,5,3176466),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72773650),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,421906),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,141571090),(2,9,5,9990162),(2,9,7,2557490194),(3,4,5,4548355),(3,4,7,1164411139),(3,5,4,344323),(3,5,6,90669315),(3,6,5,6635779),(3,6,7,1698793219),(3,7,4,491779),(3,7,6,124076291),(3,8,5,8847651),(3,8,7,2271559939),(3,9,4,622851),(3,9,6,159842595),(4,5,5,5664788),(4,5,7,1450741780),(4,6,4,421908),(4,6,6,108564500),(4,7,5,7901204),(4,7,7,2022715924),(4,8,4,552980),(4,8,6,141570580),(4,9,5,9990164),(4,9,7,2557489684),(5,6,5,6750533),(5,6,7,1737032005),(5,7,4,459077),(5,7,6,126419269),(5,8,5,8847685),(5,8,7,2265129285),(5,9,4,590149),(5,9,6,159842629),(6,7,5,7345238),(6,7,7,2022708310),(6,8,4,529494),(6,8,6,141562966),(6,9,5,9442390),(6,9,7,2557482070),(7,8,5,8463111),(7,8,7,2298561895),(7,9,4,622855),(7,9,6,159458055),(8,9,5,9450008),(8,9,7,2423673880)],
  #[(0,1,5,1610288),(0,1,7,410407984),(0,2,4,170000),(0,2,6,36984432),(0,3,5,3315728),(0,3,7,878082064),(0,4,4,274960),(0,4,6,72775696),(0,5,5,5517840),(0,5,7,1450742288),(0,6,4,423952),(0,6,6,106181136),(0,7,5,7901712),(0,7,7,1985229328),(0,8,4,561680),(0,8,6,141972528),(0,9,5,9966128),(0,9,7,2557891632),(1,2,5,2721537),(1,2,7,591750913),(1,3,4,207105),(1,3,6,54880001),(1,4,5,4548353),(1,4,7,1126795009),(1,5,4,344833),(1,5,6,88287489),(1,6,5,6636289),(1,6,7,1737040641),(1,7,4,493825),(1,7,6,126427905),(1,8,5,8987393),(1,8,7,2271560449),(1,9,4,598785),(1,9,6,159843105),(2,3,5,3176466),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72773650),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,421906),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,141972530),(2,9,5,9990162),(2,9,7,2423673906),(3,4,5,4548355),(3,4,7,1164411139),(3,5,4,354051),(3,5,6,90669315),(3,6,5,6783235),(3,6,7,1737040131),(3,7,4,491779),(3,7,6,126427395),(3,8,5,8986883),(3,8,7,2164745539),(3,9,4,598275),(3,9,6,153192195),(4,5,5,5664820),(4,5,7,1450709044),(4,6,4,421940),(4,6,6,108531764),(4,7,5,7868468),(4,7,7,2022838324),(4,8,4,528436),(4,8,6,143790132),(4,9,5,9572404),(4,9,7,2451075124),(5,6,5,6751045),(5,6,7,1736508229),(5,7,4,459589),(5,7,6,125895493),(5,8,5,8454981),(5,8,7,2300642117),(5,9,4,590661),(5,9,6,153158469),(6,7,5,7353430),(6,7,7,2014327894),(6,8,4,528502),(6,8,6,135279702),(6,9,5,9450582),(6,9,7,2450535510),(7,8,5,8986887),(7,8,7,2164475239),(7,9,4,598279),(7,9,6,159458055),(8,9,5,9580568),(8,9,7,2419349112)],
  #[(0,1,5,1201200),(0,1,7,305419888),(0,2,4,152624),(0,2,6,36984432),(0,3,5,3428880),(0,3,7,877828208),(0,4,4,274960),(0,4,6,70407792),(0,5,5,5517840),(0,5,7,1450742288),(0,6,4,414224),(0,6,6,106181136),(0,7,5,7754256),(0,7,7,1985229328),(0,8,4,561680),(0,8,6,141971984),(0,9,5,9589808),(0,9,7,2557891088),(1,2,5,2441985),(1,2,7,591750913),(1,3,4,207105),(1,3,6,52782849),(1,4,5,4530945),(1,4,7,1126524673),(1,5,4,336641),(1,5,6,86607617),(1,6,5,6628097),(1,6,7,1737040641),(1,7,4,493825),(1,7,6,124068609),(1,8,5,8987393),(1,8,7,2271552257),(1,9,4,598785),(1,9,6,153436929),(2,3,5,3176018),(2,3,7,878080018),(2,4,4,274450),(2,4,6,72773650),(2,5,5,5517330),(2,5,7,1450741778),(2,6,4,421906),(2,6,6,106180626),(2,7,5,7901202),(2,7,7,1985228818),(2,8,4,552978),(2,8,6,141972530),(2,9,5,9990162),(2,9,7,2423673906),(3,4,5,4530435),(3,4,7,1160349443),(3,5,4,336131),(3,5,6,86607619),(3,6,5,6627587),(3,6,7,1737040131),(3,7,4,493827),(3,7,6,124068099),(3,8,5,8986883),(3,8,7,2271551747),(3,9,4,598275),(3,9,6,153446147),(4,5,5,5378100),(4,5,7,1385721908),(4,6,4,421940),(4,6,6,106041396),(4,7,5,7901236),(4,7,7,1985089588),(4,8,4,553012),(4,8,6,143790132),(4,9,5,9572404),(4,9,7,2455138356),(5,6,5,6750501),(5,6,7,1737031973),(5,7,4,459045),(5,7,6,126419237),(5,8,5,8847653),(5,8,7,2300642117),(5,9,4,590117),(5,9,6,159842597),(6,7,5,7344726),(6,7,7,2022707798),(6,8,4,561750),(6,8,6,141562454),(6,9,5,9441878),(6,9,7,2557481558),(7,8,5,8986887),(7,8,7,2300920583),(7,9,4,598279),(7,9,6,153436935),(8,9,5,9572472),(8,9,7,2454990968)]
]

def P0 : Nat := 341 -- 0b0101010101
def P1 : Nat := 682 -- 0b1010101010

def adjChords (m : Nat) : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], acc => acc
  | k, (u, v) :: cs, acc =>
    let acc' := if m.testBit k then acc ||| (1 <<< (10 * u + v)) ||| (1 <<< (10 * v + u)) else acc
    adjChords m (k + 1) cs acc'

def baseC10Adj : Nat :=
  (List.range 10).foldl (fun acc i =>
    let j := (i + 1) % 10
    acc ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))) 0

def adjNat (m : Nat) : Nat :=
  adjChords m 0 chords baseC10Adj

def popc25 (m : Nat) : Nat :=
  (List.range 25).foldl (fun acc k => if m.testBit k then acc + 1 else acc) 0

def popc10 (m : Nat) : Nat :=
  (List.range 10).foldl (fun acc k => if m.testBit k then acc + 1 else acc) 0

def degOf (adj v : Nat) : Nat :=
  (List.range 10).foldl (fun acc u => if adj.testBit (10 * v + u) then acc + 1 else acc) 0

def applyDLoop (m : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | k, img :: rest, acc =>
    let acc' := if m.testBit k then acc ||| (1 <<< img) else acc
    applyDLoop m (k + 1) rest acc'

def applyD (m dIdx : Nat) : Nat :=
  applyDLoop m 0 (lookupDMap dIdx) 0

def checkPathSteps (adj : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, _seen, dst => cur == dst
  | rem + 1, w, cur, seen, dst =>
    let nxt := w &&& 15
    nxt < 10 && !(seen.testBit nxt) && adj.testBit (10 * cur + nxt) &&
      checkPathSteps adj rem (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst

def checkPath (adj w edges u0 uEnd : Nat) : Bool :=
  let cur := w &&& 15
  cur == u0 && cur < 10 && checkPathSteps adj edges (w >>> 4) cur (1 <<< cur) uEnd

def checkPath8OmitSteps (adj : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, seen, dst, vOm => cur == dst && !(seen.testBit vOm)
  | rem + 1, w, cur, seen, dst, vOm =>
    let nxt := w &&& 15
    nxt < 10 && !(seen.testBit nxt) && adj.testBit (10 * cur + nxt) &&
      checkPath8OmitSteps adj rem (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst vOm

def checkPath8Omit (adj w u0 uEnd vOm : Nat) : Bool :=
  let cur := w &&& 15
  cur == u0 && cur < 10 && checkPath8OmitSteps adj 8 (w >>> 4) cur (1 <<< cur) uEnd vOm

def edge12 (adj smS smT a b : Nat) : Bool :=
  if a < 10 && b < 10 then adj.testBit (10 * a + b)
  else if a == 10 && b < 10 then smS.testBit b
  else if b == 10 && a < 10 then smS.testBit a
  else if a == 11 && b < 10 then smT.testBit b
  else if b == 11 && a < 10 then smT.testBit a
  else false

def checkCompatSteps (adj smS smT v0 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, _seen => edge12 adj smS smT cur v0
  | rem + 1, w, cur, seen =>
    let nxt := w &&& 15
    nxt < 12 && !(seen.testBit nxt) && edge12 adj smS smT cur nxt &&
      checkCompatSteps adj smS smT v0 rem (w >>> 4) nxt (seen ||| (1 <<< nxt))

def checkCompatC9 (adj smS smT w : Nat) : Bool :=
  let v0 := w &&& 15
  v0 < 12 && checkCompatSteps adj smS smT v0 8 (w >>> 4) v0 (1 <<< v0)

def checkMinRegOne (mrIdx : Nat) : Bool :=
  let m := minRegMasks[mrIdx]!
  let adj := adjNat m
  let wits := minRegWits[mrIdx]!
  ((m &&& evenMask) == 0) &&
  (wits.size == 90) &&
  (List.range 10).all (fun i =>
    (List.range 10).all (fun j =>
      if j <= i then true
      else
        let pairIdx := i * (19 - i) / 2 + (j - i - 1)
        let (l1, l2) := if i % 2 == j % 2 then (4, 6) else (5, 7)
        let (a1, b1, c1, pw1) := wits[2 * pairIdx]!
        let (a2, b2, c2, pw2) := wits[2 * pairIdx + 1]!
        a1 == i && b1 == j && c1 == l1 && checkPath adj pw1 l1 i j &&
        a2 == i && b2 == j && c2 == l2 && checkPath adj pw2 l2 i j))

lemma minRegs_verified : (List.range 20).all checkMinRegOne = true := by decide

lemma base_masks_verified :
    lookupExc 0 == 0 && popc25 (lookupExc 58) == 1 && (lookupExc 58 &&& evenMask) != 0 := by decide

def isPure (sm : Nat) : Bool := ((sm &&& P0) == sm) || ((sm &&& P1) == sm)

def isIndepOn (adj mask : Nat) : Bool :=
  (List.range 10).all (fun u =>
    if mask.testBit u then
      (List.range 10).all (fun v => if mask.testBit v then !(adj.testBit (10 * u + v)) else true)
    else true)

def checkMaskWit (adj sm sz kind vOm pw : Nat) : Bool :=
  if kind == 1 then
    let u0 := pw &&& 15
    let uEnd := (pw >>> 28) &&& 15
    u0 != uEnd && sm.testBit u0 && sm.testBit uEnd && checkPath adj pw 7 u0 uEnd
  else if kind == 2 then
    let u0 := pw &&& 15
    let uEnd := (pw >>> 32) &&& 15
    let req := sz - (if sm.testBit vOm then 1 else 0)
    u0 != uEnd && sm.testBit u0 && sm.testBit uEnd && vOm < 10 && degOf adj vOm < req && checkPath8Omit adj pw u0 uEnd vOm
  else false

def checkTransList (idx m adj : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], [] => true
  | c, (u, v) :: cs, (kind, a, b) :: rs =>
    let ok :=
      if m.testBit c then true
      else if idx < 58 && evenMask.testBit c then true
      else if kind == 1 then checkPath adj a 8 u v
      else if kind == 2 then
        (if idx < 58 then a < 58 else 58 <= a && a < 538) &&
        b < 20 && applyD (m ||| (1 <<< c)) b == lookupExc a
      else if kind == 3 then
        idx < 58 && a < 20 && b < 20 &&
        let img := applyD (lookupMinReg a) b
        ((m ||| (1 <<< c)) &&& img) == img
      else false
    ok && checkTransList idx m adj (c + 1) cs rs
  | _, _, _ => false

def checkStList (adj sz : Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | sm :: sms, (kd, vo, pw) :: sts =>
    (kd == 0 || checkMaskWit adj sm sz kd vo pw) && checkStList adj sz sms sts
  | _, _ => false

def collectAdmIdx : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat)
  | _, [], _ => []
  | _, _, [] => []
  | i, sm :: sms, (kd, _, _) :: sts =>
    if kd == 0 then (i, sm) :: collectAdmIdx (i + 1) sms sts else collectAdmIdx (i + 1) sms sts

def checkSt2List (adj : Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | sm :: sms, (kd, vo, pw) :: sts =>
    let ok :=
      if kd == 1 || kd == 2 then checkMaskWit adj sm 2 kd vo pw
      else if kd == 3 then
        let u0 := pw &&& 15
        let uEnd := (pw >>> 24) &&& 15
        isPure sm && u0 != uEnd && sm.testBit u0 && sm.testBit uEnd && checkPath adj pw 6 u0 uEnd
      else if kd == 4 then !(isPure sm)
      else false
    ok && checkSt2List adj sms sts
  | _, _ => false

def collectMix2 : List Nat → List (Nat × Nat × Nat) → List Nat
  | [], _ => []
  | _, [] => []
  | sm :: sms, (kd, _, _) :: sts =>
    if kd == 4 then sm :: collectMix2 sms sts else collectMix2 sms sts

def buildIncompBits : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (si, ti, _) :: rest, acc => buildIncompBits rest (acc ||| (1 <<< (50 * si + ti)))

def checkIncompList (adj : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (si, ti, pw) :: rest =>
    si < 75 && ti < 50 && checkCompatC9 adj (lookupS34_3 si) (lookupS33 ti) pw &&
      checkIncompList adj rest

def checkExcOne (idx : Nat)
    (row : List (Nat × Nat × Nat))
    (st4 st3 : List (Nat × Nat × Nat))
    (incomp : List (Nat × Nat × Nat))
    (I0 I1 : Nat)
    (st2 : List (Nat × Nat × Nat)) : Bool :=
  let m := lookupExc idx
  let adj := adjNat m
  let k := 10 + popc25 m
  let parOk := if idx < 58 then (m &&& evenMask) == 0 else (m &&& evenMask) != 0
  let transOk := checkTransList idx m adj 0 chords row
  let certA := k <= 19
  let st4Ok := checkStList adj 4 s3_4 st4
  let st3Ok := checkStList adj 3 s3_3 st3
  let incompOk := checkIncompList adj incomp
  let incompBits := buildIncompBits incomp 0
  let adm4 := collectAdmIdx 0 s3_4 st4
  let adm3 := collectAdmIdx 0 s3_3 st3
  let certBC := adm4.all (fun (si, sm) =>
    let compat3 := adm3.filter (fun (ti, _) => !(incompBits.testBit (50 * si + ti)))
    if !(isPure sm) then compat3.isEmpty
    else
      let pSame := if (sm &&& P0) == sm then P0 else P1
      let pOpp  := if pSame == P0 then P1 else P0
      let ie := (List.range 10).foldl (fun acc u =>
        if sm.testBit u then
          acc + (List.range 10).foldl (fun a2 v =>
            if sm.testBit v && adj.testBit (10 * u + v) then a2 + 1 else a2) 0
        else acc) 0
      let full := (List.range 10).foldl (fun acc v =>
        if !(sm.testBit v) && (List.range 10).all (fun u => !(sm.testBit u) || adj.testBit (10 * v + u))
        then acc + 1 else acc) 0
      (adm4.length == 1) &&
      compat3.all (fun (_, t) => (t &&& pSame) == t) &&
      isIndepOn adj pOpp &&
      (ie == 2) && (3 <= full))
  let certD := adm3.all (fun (si, sm) =>
    if isPure sm then true
    else
      let compat3 := adm3.filter (fun (ti, _) => !(incompBits.testBit (50 * (25 + si) + ti)))
      let d1 := (k < 16) || compat3.isEmpty
      let d2 := !(compat3.any (fun (_, t) => isPure t)) ||
        let uList := sm :: compat3.map Prod.snd
        uList.all (fun x => uList.all (fun y =>
          (List.range 10).any (fun i =>
            x.testBit i && (y.testBit ((i + 2) % 10) || y.testBit ((i + 8) % 10)))))
      d1 && d2)
  let hasL := adm3.any (fun (_, t) => (t &&& P0) == t)
  let hasM := adm3.any (fun (_, t) => (t &&& P1) == t)
  let certE := !(hasL && hasM) || (
    ((I0 &&& P0) == I0) && ((I1 &&& P1) == I1) &&
    isIndepOn adj I0 && isIndepOn adj I1 &&
    (8 <= popc10 I0 + popc10 I1) &&
    (k < 17 || (
      checkSt2List adj s3_2 st2 &&
      match collectMix2 s3_2 st2 with
      | [] => true
      | [sm] => (k == 17) && (List.range 5).any (fun i => sm == ((1 <<< i) ||| (1 <<< (i + 5))))
      | _ => false)))
  parOk && transOk && certA && st4Ok && st3Ok && incompOk && certBC && certD && certE

end R3C9C10Cert
