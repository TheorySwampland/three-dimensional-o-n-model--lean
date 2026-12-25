module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Mirror

/-! Center and difference angles at reflected sites. The sites in the
mirror use one free angle each and have no difference angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open NonGaussian.Bridge

variable {I : Type} (F : Position.Fold I)

def turn (z : Sample I) (i : I) : Circle :=
  if F.level i = 0 then z.1 i else
    if F.level i < 0 then z.1 i * z.2 i else z.1 (F.mirror i) / z.2 (F.mirror i)

theorem turn_fixed (z : Sample I) {i : I} (h : F.level i = 0) : turn F z i = z.1 i :=
  ite_eq_left h

theorem turn_near (z : Sample I) {i : I} (h : near F i) : turn F z i = z.1 i * z.2 i := by
  unfold near at h
  rw [turn, ite_eq_right h.ne, ite_eq_left h]

theorem turn_mirror (z : Sample I) {i : I} (h : near F i) :
    turn F z (F.mirror i) = z.1 i / z.2 i := by
  unfold near at h
  rw [turn, F.flip, ite_eq_right (by omega), ite_eq_right (by omega), F.involutive i]

theorem continuous_turn : Continuous (turn F) := by
  apply continuous_pi
  intro i
  by_cases hi : F.level i = 0
  · simp only [turn, ite_eq_left hi]
    exact (continuous_apply _).comp continuous_fst
  by_cases hn : F.level i < 0
  · simp only [turn, ite_eq_right hi, ite_eq_left hn]
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  simp only [turn, ite_eq_right hi, ite_eq_right hn]
  exact ((continuous_apply _).comp continuous_fst).div' ((continuous_apply _).comp continuous_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
