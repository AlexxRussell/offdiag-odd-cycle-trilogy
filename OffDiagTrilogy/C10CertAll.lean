module

public import OffDiagTrilogy.C10CertCommon
public import OffDiagTrilogy.C10CertPart0
public import OffDiagTrilogy.C10CertPart1
public import OffDiagTrilogy.C10CertPart2
public import OffDiagTrilogy.C10CertPart3
public import OffDiagTrilogy.C10CertPart4

@[expose] public section

namespace R3C9C10Cert

def ExcVerified (idx : Nat) : Prop :=
  ∃ row st4 st3 incomp I0 I1 st2,
    checkExcOne idx row st4 st3 incomp I0 I1 st2 = true

private lemma and_l {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true a b).mp h).1
private lemma and_r {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true a b).mp h).2

private lemma chunk0_all : ExcVerified 0 ∧ ExcVerified 1 ∧ ExcVerified 2 ∧ ExcVerified 3 ∧ ExcVerified 4 ∧ ExcVerified 5 ∧ ExcVerified 6 ∧ ExcVerified 7 ∧ ExcVerified 8 ∧ ExcVerified 9 ∧ ExcVerified 10 ∧ ExcVerified 11 ∧ ExcVerified 12 ∧ ExcVerified 13 ∧ ExcVerified 14 ∧ ExcVerified 15 ∧ ExcVerified 16 ∧ ExcVerified 17 := by
  have h := chunk0_verified
  unfold checkChunk0 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk1_all : ExcVerified 18 ∧ ExcVerified 19 ∧ ExcVerified 20 ∧ ExcVerified 21 ∧ ExcVerified 22 ∧ ExcVerified 23 ∧ ExcVerified 24 ∧ ExcVerified 25 ∧ ExcVerified 26 ∧ ExcVerified 27 ∧ ExcVerified 28 ∧ ExcVerified 29 ∧ ExcVerified 30 ∧ ExcVerified 31 ∧ ExcVerified 32 ∧ ExcVerified 33 ∧ ExcVerified 34 ∧ ExcVerified 35 := by
  have h := chunk1_verified
  unfold checkChunk1 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk2_all : ExcVerified 36 ∧ ExcVerified 37 ∧ ExcVerified 38 ∧ ExcVerified 39 ∧ ExcVerified 40 ∧ ExcVerified 41 ∧ ExcVerified 42 ∧ ExcVerified 43 ∧ ExcVerified 44 ∧ ExcVerified 45 ∧ ExcVerified 46 ∧ ExcVerified 47 ∧ ExcVerified 48 ∧ ExcVerified 49 ∧ ExcVerified 50 ∧ ExcVerified 51 ∧ ExcVerified 52 ∧ ExcVerified 53 := by
  have h := chunk2_verified
  unfold checkChunk2 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk3_all : ExcVerified 54 ∧ ExcVerified 55 ∧ ExcVerified 56 ∧ ExcVerified 57 ∧ ExcVerified 58 ∧ ExcVerified 59 ∧ ExcVerified 60 ∧ ExcVerified 61 ∧ ExcVerified 62 ∧ ExcVerified 63 ∧ ExcVerified 64 ∧ ExcVerified 65 ∧ ExcVerified 66 ∧ ExcVerified 67 ∧ ExcVerified 68 ∧ ExcVerified 69 ∧ ExcVerified 70 ∧ ExcVerified 71 := by
  have h := chunk3_verified
  unfold checkChunk3 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk4_all : ExcVerified 72 ∧ ExcVerified 73 ∧ ExcVerified 74 ∧ ExcVerified 75 ∧ ExcVerified 76 ∧ ExcVerified 77 ∧ ExcVerified 78 ∧ ExcVerified 79 ∧ ExcVerified 80 ∧ ExcVerified 81 ∧ ExcVerified 82 ∧ ExcVerified 83 ∧ ExcVerified 84 ∧ ExcVerified 85 ∧ ExcVerified 86 ∧ ExcVerified 87 ∧ ExcVerified 88 ∧ ExcVerified 89 := by
  have h := chunk4_verified
  unfold checkChunk4 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk5_all : ExcVerified 90 ∧ ExcVerified 91 ∧ ExcVerified 92 ∧ ExcVerified 93 ∧ ExcVerified 94 ∧ ExcVerified 95 ∧ ExcVerified 96 ∧ ExcVerified 97 ∧ ExcVerified 98 ∧ ExcVerified 99 ∧ ExcVerified 100 ∧ ExcVerified 101 ∧ ExcVerified 102 ∧ ExcVerified 103 ∧ ExcVerified 104 ∧ ExcVerified 105 ∧ ExcVerified 106 ∧ ExcVerified 107 := by
  have h := chunk5_verified
  unfold checkChunk5 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk6_all : ExcVerified 108 ∧ ExcVerified 109 ∧ ExcVerified 110 ∧ ExcVerified 111 ∧ ExcVerified 112 ∧ ExcVerified 113 ∧ ExcVerified 114 ∧ ExcVerified 115 ∧ ExcVerified 116 ∧ ExcVerified 117 ∧ ExcVerified 118 ∧ ExcVerified 119 ∧ ExcVerified 120 ∧ ExcVerified 121 ∧ ExcVerified 122 ∧ ExcVerified 123 ∧ ExcVerified 124 ∧ ExcVerified 125 := by
  have h := chunk6_verified
  unfold checkChunk6 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk7_all : ExcVerified 126 ∧ ExcVerified 127 ∧ ExcVerified 128 ∧ ExcVerified 129 ∧ ExcVerified 130 ∧ ExcVerified 131 ∧ ExcVerified 132 ∧ ExcVerified 133 ∧ ExcVerified 134 ∧ ExcVerified 135 ∧ ExcVerified 136 ∧ ExcVerified 137 ∧ ExcVerified 138 ∧ ExcVerified 139 ∧ ExcVerified 140 ∧ ExcVerified 141 ∧ ExcVerified 142 ∧ ExcVerified 143 := by
  have h := chunk7_verified
  unfold checkChunk7 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk8_all : ExcVerified 144 ∧ ExcVerified 145 ∧ ExcVerified 146 ∧ ExcVerified 147 ∧ ExcVerified 148 ∧ ExcVerified 149 ∧ ExcVerified 150 ∧ ExcVerified 151 ∧ ExcVerified 152 ∧ ExcVerified 153 ∧ ExcVerified 154 ∧ ExcVerified 155 ∧ ExcVerified 156 ∧ ExcVerified 157 ∧ ExcVerified 158 ∧ ExcVerified 159 ∧ ExcVerified 160 ∧ ExcVerified 161 := by
  have h := chunk8_verified
  unfold checkChunk8 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk9_all : ExcVerified 162 ∧ ExcVerified 163 ∧ ExcVerified 164 ∧ ExcVerified 165 ∧ ExcVerified 166 ∧ ExcVerified 167 ∧ ExcVerified 168 ∧ ExcVerified 169 ∧ ExcVerified 170 ∧ ExcVerified 171 ∧ ExcVerified 172 ∧ ExcVerified 173 ∧ ExcVerified 174 ∧ ExcVerified 175 ∧ ExcVerified 176 ∧ ExcVerified 177 ∧ ExcVerified 178 ∧ ExcVerified 179 := by
  have h := chunk9_verified
  unfold checkChunk9 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk10_all : ExcVerified 180 ∧ ExcVerified 181 ∧ ExcVerified 182 ∧ ExcVerified 183 ∧ ExcVerified 184 ∧ ExcVerified 185 ∧ ExcVerified 186 ∧ ExcVerified 187 ∧ ExcVerified 188 ∧ ExcVerified 189 ∧ ExcVerified 190 ∧ ExcVerified 191 ∧ ExcVerified 192 ∧ ExcVerified 193 ∧ ExcVerified 194 ∧ ExcVerified 195 ∧ ExcVerified 196 ∧ ExcVerified 197 := by
  have h := chunk10_verified
  unfold checkChunk10 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk11_all : ExcVerified 198 ∧ ExcVerified 199 ∧ ExcVerified 200 ∧ ExcVerified 201 ∧ ExcVerified 202 ∧ ExcVerified 203 ∧ ExcVerified 204 ∧ ExcVerified 205 ∧ ExcVerified 206 ∧ ExcVerified 207 ∧ ExcVerified 208 ∧ ExcVerified 209 ∧ ExcVerified 210 ∧ ExcVerified 211 ∧ ExcVerified 212 ∧ ExcVerified 213 ∧ ExcVerified 214 ∧ ExcVerified 215 := by
  have h := chunk11_verified
  unfold checkChunk11 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk12_all : ExcVerified 216 ∧ ExcVerified 217 ∧ ExcVerified 218 ∧ ExcVerified 219 ∧ ExcVerified 220 ∧ ExcVerified 221 ∧ ExcVerified 222 ∧ ExcVerified 223 ∧ ExcVerified 224 ∧ ExcVerified 225 ∧ ExcVerified 226 ∧ ExcVerified 227 ∧ ExcVerified 228 ∧ ExcVerified 229 ∧ ExcVerified 230 ∧ ExcVerified 231 ∧ ExcVerified 232 ∧ ExcVerified 233 := by
  have h := chunk12_verified
  unfold checkChunk12 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk13_all : ExcVerified 234 ∧ ExcVerified 235 ∧ ExcVerified 236 ∧ ExcVerified 237 ∧ ExcVerified 238 ∧ ExcVerified 239 ∧ ExcVerified 240 ∧ ExcVerified 241 ∧ ExcVerified 242 ∧ ExcVerified 243 ∧ ExcVerified 244 ∧ ExcVerified 245 ∧ ExcVerified 246 ∧ ExcVerified 247 ∧ ExcVerified 248 ∧ ExcVerified 249 ∧ ExcVerified 250 ∧ ExcVerified 251 := by
  have h := chunk13_verified
  unfold checkChunk13 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk14_all : ExcVerified 252 ∧ ExcVerified 253 ∧ ExcVerified 254 ∧ ExcVerified 255 ∧ ExcVerified 256 ∧ ExcVerified 257 ∧ ExcVerified 258 ∧ ExcVerified 259 ∧ ExcVerified 260 ∧ ExcVerified 261 ∧ ExcVerified 262 ∧ ExcVerified 263 ∧ ExcVerified 264 ∧ ExcVerified 265 ∧ ExcVerified 266 ∧ ExcVerified 267 ∧ ExcVerified 268 ∧ ExcVerified 269 := by
  have h := chunk14_verified
  unfold checkChunk14 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk15_all : ExcVerified 270 ∧ ExcVerified 271 ∧ ExcVerified 272 ∧ ExcVerified 273 ∧ ExcVerified 274 ∧ ExcVerified 275 ∧ ExcVerified 276 ∧ ExcVerified 277 ∧ ExcVerified 278 ∧ ExcVerified 279 ∧ ExcVerified 280 ∧ ExcVerified 281 ∧ ExcVerified 282 ∧ ExcVerified 283 ∧ ExcVerified 284 ∧ ExcVerified 285 ∧ ExcVerified 286 ∧ ExcVerified 287 := by
  have h := chunk15_verified
  unfold checkChunk15 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk16_all : ExcVerified 288 ∧ ExcVerified 289 ∧ ExcVerified 290 ∧ ExcVerified 291 ∧ ExcVerified 292 ∧ ExcVerified 293 ∧ ExcVerified 294 ∧ ExcVerified 295 ∧ ExcVerified 296 ∧ ExcVerified 297 ∧ ExcVerified 298 ∧ ExcVerified 299 ∧ ExcVerified 300 ∧ ExcVerified 301 ∧ ExcVerified 302 ∧ ExcVerified 303 ∧ ExcVerified 304 ∧ ExcVerified 305 := by
  have h := chunk16_verified
  unfold checkChunk16 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk17_all : ExcVerified 306 ∧ ExcVerified 307 ∧ ExcVerified 308 ∧ ExcVerified 309 ∧ ExcVerified 310 ∧ ExcVerified 311 ∧ ExcVerified 312 ∧ ExcVerified 313 ∧ ExcVerified 314 ∧ ExcVerified 315 ∧ ExcVerified 316 ∧ ExcVerified 317 ∧ ExcVerified 318 ∧ ExcVerified 319 ∧ ExcVerified 320 ∧ ExcVerified 321 ∧ ExcVerified 322 ∧ ExcVerified 323 := by
  have h := chunk17_verified
  unfold checkChunk17 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk18_all : ExcVerified 324 ∧ ExcVerified 325 ∧ ExcVerified 326 ∧ ExcVerified 327 ∧ ExcVerified 328 ∧ ExcVerified 329 ∧ ExcVerified 330 ∧ ExcVerified 331 ∧ ExcVerified 332 ∧ ExcVerified 333 ∧ ExcVerified 334 ∧ ExcVerified 335 ∧ ExcVerified 336 ∧ ExcVerified 337 ∧ ExcVerified 338 ∧ ExcVerified 339 ∧ ExcVerified 340 ∧ ExcVerified 341 := by
  have h := chunk18_verified
  unfold checkChunk18 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk19_all : ExcVerified 342 ∧ ExcVerified 343 ∧ ExcVerified 344 ∧ ExcVerified 345 ∧ ExcVerified 346 ∧ ExcVerified 347 ∧ ExcVerified 348 ∧ ExcVerified 349 ∧ ExcVerified 350 ∧ ExcVerified 351 ∧ ExcVerified 352 ∧ ExcVerified 353 ∧ ExcVerified 354 ∧ ExcVerified 355 ∧ ExcVerified 356 ∧ ExcVerified 357 ∧ ExcVerified 358 ∧ ExcVerified 359 := by
  have h := chunk19_verified
  unfold checkChunk19 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk20_all : ExcVerified 360 ∧ ExcVerified 361 ∧ ExcVerified 362 ∧ ExcVerified 363 ∧ ExcVerified 364 ∧ ExcVerified 365 ∧ ExcVerified 366 ∧ ExcVerified 367 ∧ ExcVerified 368 ∧ ExcVerified 369 ∧ ExcVerified 370 ∧ ExcVerified 371 ∧ ExcVerified 372 ∧ ExcVerified 373 ∧ ExcVerified 374 ∧ ExcVerified 375 ∧ ExcVerified 376 ∧ ExcVerified 377 := by
  have h := chunk20_verified
  unfold checkChunk20 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk21_all : ExcVerified 378 ∧ ExcVerified 379 ∧ ExcVerified 380 ∧ ExcVerified 381 ∧ ExcVerified 382 ∧ ExcVerified 383 ∧ ExcVerified 384 ∧ ExcVerified 385 ∧ ExcVerified 386 ∧ ExcVerified 387 ∧ ExcVerified 388 ∧ ExcVerified 389 ∧ ExcVerified 390 ∧ ExcVerified 391 ∧ ExcVerified 392 ∧ ExcVerified 393 ∧ ExcVerified 394 ∧ ExcVerified 395 := by
  have h := chunk21_verified
  unfold checkChunk21 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk22_all : ExcVerified 396 ∧ ExcVerified 397 ∧ ExcVerified 398 ∧ ExcVerified 399 ∧ ExcVerified 400 ∧ ExcVerified 401 ∧ ExcVerified 402 ∧ ExcVerified 403 ∧ ExcVerified 404 ∧ ExcVerified 405 ∧ ExcVerified 406 ∧ ExcVerified 407 ∧ ExcVerified 408 ∧ ExcVerified 409 ∧ ExcVerified 410 ∧ ExcVerified 411 ∧ ExcVerified 412 ∧ ExcVerified 413 := by
  have h := chunk22_verified
  unfold checkChunk22 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk23_all : ExcVerified 414 ∧ ExcVerified 415 ∧ ExcVerified 416 ∧ ExcVerified 417 ∧ ExcVerified 418 ∧ ExcVerified 419 ∧ ExcVerified 420 ∧ ExcVerified 421 ∧ ExcVerified 422 ∧ ExcVerified 423 ∧ ExcVerified 424 ∧ ExcVerified 425 ∧ ExcVerified 426 ∧ ExcVerified 427 ∧ ExcVerified 428 ∧ ExcVerified 429 ∧ ExcVerified 430 ∧ ExcVerified 431 := by
  have h := chunk23_verified
  unfold checkChunk23 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk24_all : ExcVerified 432 ∧ ExcVerified 433 ∧ ExcVerified 434 ∧ ExcVerified 435 ∧ ExcVerified 436 ∧ ExcVerified 437 ∧ ExcVerified 438 ∧ ExcVerified 439 ∧ ExcVerified 440 ∧ ExcVerified 441 ∧ ExcVerified 442 ∧ ExcVerified 443 ∧ ExcVerified 444 ∧ ExcVerified 445 ∧ ExcVerified 446 ∧ ExcVerified 447 ∧ ExcVerified 448 ∧ ExcVerified 449 := by
  have h := chunk24_verified
  unfold checkChunk24 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk25_all : ExcVerified 450 ∧ ExcVerified 451 ∧ ExcVerified 452 ∧ ExcVerified 453 ∧ ExcVerified 454 ∧ ExcVerified 455 ∧ ExcVerified 456 ∧ ExcVerified 457 ∧ ExcVerified 458 ∧ ExcVerified 459 ∧ ExcVerified 460 ∧ ExcVerified 461 ∧ ExcVerified 462 ∧ ExcVerified 463 ∧ ExcVerified 464 ∧ ExcVerified 465 ∧ ExcVerified 466 ∧ ExcVerified 467 := by
  have h := chunk25_verified
  unfold checkChunk25 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk26_all : ExcVerified 468 ∧ ExcVerified 469 ∧ ExcVerified 470 ∧ ExcVerified 471 ∧ ExcVerified 472 ∧ ExcVerified 473 ∧ ExcVerified 474 ∧ ExcVerified 475 ∧ ExcVerified 476 ∧ ExcVerified 477 ∧ ExcVerified 478 ∧ ExcVerified 479 ∧ ExcVerified 480 ∧ ExcVerified 481 ∧ ExcVerified 482 ∧ ExcVerified 483 ∧ ExcVerified 484 ∧ ExcVerified 485 := by
  have h := chunk26_verified
  unfold checkChunk26 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk27_all : ExcVerified 486 ∧ ExcVerified 487 ∧ ExcVerified 488 ∧ ExcVerified 489 ∧ ExcVerified 490 ∧ ExcVerified 491 ∧ ExcVerified 492 ∧ ExcVerified 493 ∧ ExcVerified 494 ∧ ExcVerified 495 ∧ ExcVerified 496 ∧ ExcVerified 497 ∧ ExcVerified 498 ∧ ExcVerified 499 ∧ ExcVerified 500 ∧ ExcVerified 501 ∧ ExcVerified 502 ∧ ExcVerified 503 := by
  have h := chunk27_verified
  unfold checkChunk27 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk28_all : ExcVerified 504 ∧ ExcVerified 505 ∧ ExcVerified 506 ∧ ExcVerified 507 ∧ ExcVerified 508 ∧ ExcVerified 509 ∧ ExcVerified 510 ∧ ExcVerified 511 ∧ ExcVerified 512 ∧ ExcVerified 513 ∧ ExcVerified 514 ∧ ExcVerified 515 ∧ ExcVerified 516 ∧ ExcVerified 517 ∧ ExcVerified 518 ∧ ExcVerified 519 ∧ ExcVerified 520 ∧ ExcVerified 521 := by
  have h := chunk28_verified
  unfold checkChunk28 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma chunk29_all : ExcVerified 522 ∧ ExcVerified 523 ∧ ExcVerified 524 ∧ ExcVerified 525 ∧ ExcVerified 526 ∧ ExcVerified 527 ∧ ExcVerified 528 ∧ ExcVerified 529 ∧ ExcVerified 530 ∧ ExcVerified 531 ∧ ExcVerified 532 ∧ ExcVerified 533 ∧ ExcVerified 534 ∧ ExcVerified 535 ∧ ExcVerified 536 ∧ ExcVerified 537 := by
  have h := chunk29_verified
  unfold checkChunk29 at h
  exact ⟨⟨_, _, _, _, _, _, _, (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l (and_l h)))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l (and_l h))))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l (and_l h)))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l (and_l h))))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l (and_l h)))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l (and_l h))))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l (and_l h)))⟩, ⟨⟨_, _, _, _, _, _, _, (and_r (and_l h))⟩, ⟨_, _, _, _, _, _, _, (and_r h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma exc_verified_chunk0 (idx : Nat) (hlo : 0 ≤ idx) (hhi : idx < 18) : ExcVerified idx := by
  have h := chunk0_all
  if heq : idx = 0 then exact heq ▸ h.1 else
  if heq : idx = 1 then exact heq ▸ h.2.1 else
  if heq : idx = 2 then exact heq ▸ h.2.2.1 else
  if heq : idx = 3 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 4 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 5 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 6 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 7 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 8 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 9 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 10 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 11 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 12 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 13 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 14 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 15 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 16 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 17 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk1 (idx : Nat) (hlo : 18 ≤ idx) (hhi : idx < 36) : ExcVerified idx := by
  have h := chunk1_all
  if heq : idx = 18 then exact heq ▸ h.1 else
  if heq : idx = 19 then exact heq ▸ h.2.1 else
  if heq : idx = 20 then exact heq ▸ h.2.2.1 else
  if heq : idx = 21 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 22 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 23 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 24 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 25 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 26 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 27 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 28 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 29 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 30 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 31 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 32 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 33 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 34 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 35 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk2 (idx : Nat) (hlo : 36 ≤ idx) (hhi : idx < 54) : ExcVerified idx := by
  have h := chunk2_all
  if heq : idx = 36 then exact heq ▸ h.1 else
  if heq : idx = 37 then exact heq ▸ h.2.1 else
  if heq : idx = 38 then exact heq ▸ h.2.2.1 else
  if heq : idx = 39 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 40 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 41 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 42 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 43 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 44 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 45 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 46 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 47 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 48 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 49 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 50 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 51 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 52 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 53 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk3 (idx : Nat) (hlo : 54 ≤ idx) (hhi : idx < 72) : ExcVerified idx := by
  have h := chunk3_all
  if heq : idx = 54 then exact heq ▸ h.1 else
  if heq : idx = 55 then exact heq ▸ h.2.1 else
  if heq : idx = 56 then exact heq ▸ h.2.2.1 else
  if heq : idx = 57 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 58 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 59 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 60 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 61 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 62 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 63 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 64 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 65 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 66 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 67 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 68 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 69 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 70 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 71 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk4 (idx : Nat) (hlo : 72 ≤ idx) (hhi : idx < 90) : ExcVerified idx := by
  have h := chunk4_all
  if heq : idx = 72 then exact heq ▸ h.1 else
  if heq : idx = 73 then exact heq ▸ h.2.1 else
  if heq : idx = 74 then exact heq ▸ h.2.2.1 else
  if heq : idx = 75 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 76 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 77 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 78 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 79 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 80 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 81 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 82 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 83 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 84 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 85 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 86 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 87 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 88 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 89 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk5 (idx : Nat) (hlo : 90 ≤ idx) (hhi : idx < 108) : ExcVerified idx := by
  have h := chunk5_all
  if heq : idx = 90 then exact heq ▸ h.1 else
  if heq : idx = 91 then exact heq ▸ h.2.1 else
  if heq : idx = 92 then exact heq ▸ h.2.2.1 else
  if heq : idx = 93 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 94 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 95 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 96 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 97 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 98 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 99 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 100 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 101 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 102 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 103 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 104 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 105 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 106 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 107 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk6 (idx : Nat) (hlo : 108 ≤ idx) (hhi : idx < 126) : ExcVerified idx := by
  have h := chunk6_all
  if heq : idx = 108 then exact heq ▸ h.1 else
  if heq : idx = 109 then exact heq ▸ h.2.1 else
  if heq : idx = 110 then exact heq ▸ h.2.2.1 else
  if heq : idx = 111 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 112 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 113 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 114 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 115 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 116 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 117 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 118 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 119 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 120 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 121 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 122 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 123 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 124 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 125 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk7 (idx : Nat) (hlo : 126 ≤ idx) (hhi : idx < 144) : ExcVerified idx := by
  have h := chunk7_all
  if heq : idx = 126 then exact heq ▸ h.1 else
  if heq : idx = 127 then exact heq ▸ h.2.1 else
  if heq : idx = 128 then exact heq ▸ h.2.2.1 else
  if heq : idx = 129 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 130 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 131 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 132 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 133 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 134 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 135 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 136 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 137 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 138 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 139 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 140 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 141 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 142 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 143 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk8 (idx : Nat) (hlo : 144 ≤ idx) (hhi : idx < 162) : ExcVerified idx := by
  have h := chunk8_all
  if heq : idx = 144 then exact heq ▸ h.1 else
  if heq : idx = 145 then exact heq ▸ h.2.1 else
  if heq : idx = 146 then exact heq ▸ h.2.2.1 else
  if heq : idx = 147 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 148 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 149 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 150 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 151 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 152 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 153 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 154 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 155 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 156 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 157 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 158 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 159 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 160 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 161 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk9 (idx : Nat) (hlo : 162 ≤ idx) (hhi : idx < 180) : ExcVerified idx := by
  have h := chunk9_all
  if heq : idx = 162 then exact heq ▸ h.1 else
  if heq : idx = 163 then exact heq ▸ h.2.1 else
  if heq : idx = 164 then exact heq ▸ h.2.2.1 else
  if heq : idx = 165 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 166 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 167 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 168 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 169 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 170 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 171 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 172 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 173 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 174 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 175 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 176 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 177 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 178 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 179 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk10 (idx : Nat) (hlo : 180 ≤ idx) (hhi : idx < 198) : ExcVerified idx := by
  have h := chunk10_all
  if heq : idx = 180 then exact heq ▸ h.1 else
  if heq : idx = 181 then exact heq ▸ h.2.1 else
  if heq : idx = 182 then exact heq ▸ h.2.2.1 else
  if heq : idx = 183 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 184 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 185 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 186 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 187 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 188 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 189 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 190 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 191 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 192 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 193 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 194 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 195 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 196 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 197 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk11 (idx : Nat) (hlo : 198 ≤ idx) (hhi : idx < 216) : ExcVerified idx := by
  have h := chunk11_all
  if heq : idx = 198 then exact heq ▸ h.1 else
  if heq : idx = 199 then exact heq ▸ h.2.1 else
  if heq : idx = 200 then exact heq ▸ h.2.2.1 else
  if heq : idx = 201 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 202 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 203 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 204 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 205 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 206 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 207 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 208 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 209 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 210 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 211 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 212 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 213 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 214 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 215 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk12 (idx : Nat) (hlo : 216 ≤ idx) (hhi : idx < 234) : ExcVerified idx := by
  have h := chunk12_all
  if heq : idx = 216 then exact heq ▸ h.1 else
  if heq : idx = 217 then exact heq ▸ h.2.1 else
  if heq : idx = 218 then exact heq ▸ h.2.2.1 else
  if heq : idx = 219 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 220 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 221 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 222 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 223 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 224 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 225 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 226 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 227 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 228 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 229 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 230 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 231 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 232 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 233 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk13 (idx : Nat) (hlo : 234 ≤ idx) (hhi : idx < 252) : ExcVerified idx := by
  have h := chunk13_all
  if heq : idx = 234 then exact heq ▸ h.1 else
  if heq : idx = 235 then exact heq ▸ h.2.1 else
  if heq : idx = 236 then exact heq ▸ h.2.2.1 else
  if heq : idx = 237 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 238 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 239 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 240 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 241 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 242 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 243 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 244 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 245 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 246 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 247 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 248 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 249 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 250 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 251 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk14 (idx : Nat) (hlo : 252 ≤ idx) (hhi : idx < 270) : ExcVerified idx := by
  have h := chunk14_all
  if heq : idx = 252 then exact heq ▸ h.1 else
  if heq : idx = 253 then exact heq ▸ h.2.1 else
  if heq : idx = 254 then exact heq ▸ h.2.2.1 else
  if heq : idx = 255 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 256 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 257 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 258 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 259 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 260 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 261 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 262 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 263 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 264 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 265 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 266 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 267 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 268 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 269 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk15 (idx : Nat) (hlo : 270 ≤ idx) (hhi : idx < 288) : ExcVerified idx := by
  have h := chunk15_all
  if heq : idx = 270 then exact heq ▸ h.1 else
  if heq : idx = 271 then exact heq ▸ h.2.1 else
  if heq : idx = 272 then exact heq ▸ h.2.2.1 else
  if heq : idx = 273 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 274 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 275 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 276 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 277 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 278 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 279 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 280 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 281 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 282 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 283 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 284 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 285 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 286 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 287 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk16 (idx : Nat) (hlo : 288 ≤ idx) (hhi : idx < 306) : ExcVerified idx := by
  have h := chunk16_all
  if heq : idx = 288 then exact heq ▸ h.1 else
  if heq : idx = 289 then exact heq ▸ h.2.1 else
  if heq : idx = 290 then exact heq ▸ h.2.2.1 else
  if heq : idx = 291 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 292 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 293 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 294 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 295 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 296 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 297 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 298 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 299 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 300 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 301 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 302 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 303 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 304 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 305 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk17 (idx : Nat) (hlo : 306 ≤ idx) (hhi : idx < 324) : ExcVerified idx := by
  have h := chunk17_all
  if heq : idx = 306 then exact heq ▸ h.1 else
  if heq : idx = 307 then exact heq ▸ h.2.1 else
  if heq : idx = 308 then exact heq ▸ h.2.2.1 else
  if heq : idx = 309 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 310 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 311 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 312 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 313 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 314 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 315 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 316 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 317 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 318 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 319 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 320 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 321 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 322 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 323 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk18 (idx : Nat) (hlo : 324 ≤ idx) (hhi : idx < 342) : ExcVerified idx := by
  have h := chunk18_all
  if heq : idx = 324 then exact heq ▸ h.1 else
  if heq : idx = 325 then exact heq ▸ h.2.1 else
  if heq : idx = 326 then exact heq ▸ h.2.2.1 else
  if heq : idx = 327 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 328 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 329 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 330 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 331 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 332 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 333 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 334 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 335 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 336 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 337 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 338 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 339 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 340 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 341 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk19 (idx : Nat) (hlo : 342 ≤ idx) (hhi : idx < 360) : ExcVerified idx := by
  have h := chunk19_all
  if heq : idx = 342 then exact heq ▸ h.1 else
  if heq : idx = 343 then exact heq ▸ h.2.1 else
  if heq : idx = 344 then exact heq ▸ h.2.2.1 else
  if heq : idx = 345 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 346 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 347 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 348 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 349 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 350 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 351 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 352 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 353 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 354 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 355 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 356 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 357 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 358 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 359 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk20 (idx : Nat) (hlo : 360 ≤ idx) (hhi : idx < 378) : ExcVerified idx := by
  have h := chunk20_all
  if heq : idx = 360 then exact heq ▸ h.1 else
  if heq : idx = 361 then exact heq ▸ h.2.1 else
  if heq : idx = 362 then exact heq ▸ h.2.2.1 else
  if heq : idx = 363 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 364 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 365 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 366 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 367 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 368 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 369 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 370 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 371 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 372 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 373 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 374 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 375 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 376 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 377 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk21 (idx : Nat) (hlo : 378 ≤ idx) (hhi : idx < 396) : ExcVerified idx := by
  have h := chunk21_all
  if heq : idx = 378 then exact heq ▸ h.1 else
  if heq : idx = 379 then exact heq ▸ h.2.1 else
  if heq : idx = 380 then exact heq ▸ h.2.2.1 else
  if heq : idx = 381 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 382 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 383 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 384 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 385 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 386 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 387 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 388 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 389 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 390 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 391 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 392 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 393 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 394 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 395 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk22 (idx : Nat) (hlo : 396 ≤ idx) (hhi : idx < 414) : ExcVerified idx := by
  have h := chunk22_all
  if heq : idx = 396 then exact heq ▸ h.1 else
  if heq : idx = 397 then exact heq ▸ h.2.1 else
  if heq : idx = 398 then exact heq ▸ h.2.2.1 else
  if heq : idx = 399 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 400 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 401 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 402 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 403 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 404 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 405 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 406 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 407 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 408 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 409 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 410 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 411 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 412 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 413 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk23 (idx : Nat) (hlo : 414 ≤ idx) (hhi : idx < 432) : ExcVerified idx := by
  have h := chunk23_all
  if heq : idx = 414 then exact heq ▸ h.1 else
  if heq : idx = 415 then exact heq ▸ h.2.1 else
  if heq : idx = 416 then exact heq ▸ h.2.2.1 else
  if heq : idx = 417 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 418 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 419 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 420 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 421 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 422 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 423 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 424 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 425 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 426 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 427 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 428 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 429 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 430 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 431 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk24 (idx : Nat) (hlo : 432 ≤ idx) (hhi : idx < 450) : ExcVerified idx := by
  have h := chunk24_all
  if heq : idx = 432 then exact heq ▸ h.1 else
  if heq : idx = 433 then exact heq ▸ h.2.1 else
  if heq : idx = 434 then exact heq ▸ h.2.2.1 else
  if heq : idx = 435 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 436 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 437 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 438 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 439 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 440 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 441 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 442 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 443 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 444 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 445 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 446 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 447 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 448 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 449 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk25 (idx : Nat) (hlo : 450 ≤ idx) (hhi : idx < 468) : ExcVerified idx := by
  have h := chunk25_all
  if heq : idx = 450 then exact heq ▸ h.1 else
  if heq : idx = 451 then exact heq ▸ h.2.1 else
  if heq : idx = 452 then exact heq ▸ h.2.2.1 else
  if heq : idx = 453 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 454 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 455 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 456 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 457 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 458 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 459 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 460 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 461 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 462 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 463 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 464 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 465 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 466 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 467 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk26 (idx : Nat) (hlo : 468 ≤ idx) (hhi : idx < 486) : ExcVerified idx := by
  have h := chunk26_all
  if heq : idx = 468 then exact heq ▸ h.1 else
  if heq : idx = 469 then exact heq ▸ h.2.1 else
  if heq : idx = 470 then exact heq ▸ h.2.2.1 else
  if heq : idx = 471 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 472 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 473 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 474 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 475 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 476 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 477 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 478 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 479 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 480 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 481 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 482 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 483 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 484 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 485 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk27 (idx : Nat) (hlo : 486 ≤ idx) (hhi : idx < 504) : ExcVerified idx := by
  have h := chunk27_all
  if heq : idx = 486 then exact heq ▸ h.1 else
  if heq : idx = 487 then exact heq ▸ h.2.1 else
  if heq : idx = 488 then exact heq ▸ h.2.2.1 else
  if heq : idx = 489 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 490 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 491 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 492 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 493 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 494 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 495 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 496 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 497 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 498 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 499 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 500 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 501 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 502 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 503 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk28 (idx : Nat) (hlo : 504 ≤ idx) (hhi : idx < 522) : ExcVerified idx := by
  have h := chunk28_all
  if heq : idx = 504 then exact heq ▸ h.1 else
  if heq : idx = 505 then exact heq ▸ h.2.1 else
  if heq : idx = 506 then exact heq ▸ h.2.2.1 else
  if heq : idx = 507 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 508 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 509 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 510 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 511 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 512 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 513 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 514 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 515 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 516 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 517 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 518 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 519 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 520 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 521 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

private lemma exc_verified_chunk29 (idx : Nat) (hlo : 522 ≤ idx) (hhi : idx < 538) : ExcVerified idx := by
  have h := chunk29_all
  if heq : idx = 522 then exact heq ▸ h.1 else
  if heq : idx = 523 then exact heq ▸ h.2.1 else
  if heq : idx = 524 then exact heq ▸ h.2.2.1 else
  if heq : idx = 525 then exact heq ▸ h.2.2.2.1 else
  if heq : idx = 526 then exact heq ▸ h.2.2.2.2.1 else
  if heq : idx = 527 then exact heq ▸ h.2.2.2.2.2.1 else
  if heq : idx = 528 then exact heq ▸ h.2.2.2.2.2.2.1 else
  if heq : idx = 529 then exact heq ▸ h.2.2.2.2.2.2.2.1 else
  if heq : idx = 530 then exact heq ▸ h.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 531 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 532 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 533 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 534 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 535 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 536 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else
  if heq : idx = 537 then exact heq ▸ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else
  omega

theorem exc_verified_of_lt (idx : Nat) (hidx : idx < 538) : ExcVerified idx := by
  if h0 : idx < 18 then exact exc_verified_chunk0 idx (by omega) h0 else
  if h1 : idx < 36 then exact exc_verified_chunk1 idx (by omega) h1 else
  if h2 : idx < 54 then exact exc_verified_chunk2 idx (by omega) h2 else
  if h3 : idx < 72 then exact exc_verified_chunk3 idx (by omega) h3 else
  if h4 : idx < 90 then exact exc_verified_chunk4 idx (by omega) h4 else
  if h5 : idx < 108 then exact exc_verified_chunk5 idx (by omega) h5 else
  if h6 : idx < 126 then exact exc_verified_chunk6 idx (by omega) h6 else
  if h7 : idx < 144 then exact exc_verified_chunk7 idx (by omega) h7 else
  if h8 : idx < 162 then exact exc_verified_chunk8 idx (by omega) h8 else
  if h9 : idx < 180 then exact exc_verified_chunk9 idx (by omega) h9 else
  if h10 : idx < 198 then exact exc_verified_chunk10 idx (by omega) h10 else
  if h11 : idx < 216 then exact exc_verified_chunk11 idx (by omega) h11 else
  if h12 : idx < 234 then exact exc_verified_chunk12 idx (by omega) h12 else
  if h13 : idx < 252 then exact exc_verified_chunk13 idx (by omega) h13 else
  if h14 : idx < 270 then exact exc_verified_chunk14 idx (by omega) h14 else
  if h15 : idx < 288 then exact exc_verified_chunk15 idx (by omega) h15 else
  if h16 : idx < 306 then exact exc_verified_chunk16 idx (by omega) h16 else
  if h17 : idx < 324 then exact exc_verified_chunk17 idx (by omega) h17 else
  if h18 : idx < 342 then exact exc_verified_chunk18 idx (by omega) h18 else
  if h19 : idx < 360 then exact exc_verified_chunk19 idx (by omega) h19 else
  if h20 : idx < 378 then exact exc_verified_chunk20 idx (by omega) h20 else
  if h21 : idx < 396 then exact exc_verified_chunk21 idx (by omega) h21 else
  if h22 : idx < 414 then exact exc_verified_chunk22 idx (by omega) h22 else
  if h23 : idx < 432 then exact exc_verified_chunk23 idx (by omega) h23 else
  if h24 : idx < 450 then exact exc_verified_chunk24 idx (by omega) h24 else
  if h25 : idx < 468 then exact exc_verified_chunk25 idx (by omega) h25 else
  if h26 : idx < 486 then exact exc_verified_chunk26 idx (by omega) h26 else
  if h27 : idx < 504 then exact exc_verified_chunk27 idx (by omega) h27 else
  if h28 : idx < 522 then exact exc_verified_chunk28 idx (by omega) h28 else
  if h29 : idx < 538 then exact exc_verified_chunk29 idx (by omega) h29 else
  omega

end R3C9C10Cert
