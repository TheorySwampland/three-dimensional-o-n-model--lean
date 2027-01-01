module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Raise

/-! Repeating the same list once per coefficient layer introduces
no new roots, even when the varying operators do not commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def rounds (l : List ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => l ++ rounds l n

theorem rounds_mem {l : List ℝ} (n : ℕ) {a : ℝ} (ha : a ∈ rounds l n) : a ∈ l := by
  induction n with
  | zero => simp [rounds] at ha
  | succ n ih => exact (List.mem_append.mp ha).elim id ih

variable {A B S D : X →L[ℝ] X} {l : List ℝ}

theorem raise_power (h : A*S = S*A) (hd : A = B + S*D)
    (hl : remove B l = 0) (n : ℕ) (x : X) :
    ∃ y, remove A (rounds l n) x = (S^n) y := by
  induction n generalizing x with
  | zero => exact ⟨x,by rw [pow_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := remove_range h hd hl x
    obtain ⟨y,hy⟩ := ih z
    refine ⟨y,?_⟩
    rw [rounds,remove_append,hz,remove_commutes h,hy,pow_succ']
    rfl

theorem remove_nilpotent (h : A*S = S*A) (hd : A = B + S*D)
    (hl : remove B l = 0) {n : ℕ} (hs : S^n = 0) :
    remove A (rounds l n) = 0 := by
  ext1 x
  obtain ⟨y,hy⟩ := raise_power h hd hl n x
  rw [hy,hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
