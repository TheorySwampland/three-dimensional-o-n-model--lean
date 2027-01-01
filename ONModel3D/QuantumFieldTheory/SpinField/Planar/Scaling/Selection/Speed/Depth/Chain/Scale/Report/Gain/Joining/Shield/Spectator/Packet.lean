module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Chain

/-! Interior and closing marks all use the same bounded transfer of a test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

open Network.Eliminate.Wall (Test Outer channel erase)
open Network.Eliminate (low)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Cut.Lattice (gate erase_formula)
open scoped Ring RealInnerProductSpace
variable {Q₀ : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q₀ Δ d)] {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q₀ Δ d)} {F : κ → Test r} {G : κ → Outer}
    {b : Prop}

theorem packet_load [Nonempty I] {B m : ℕ}
    {F : ∀ j, κ → Test j} {G : ℕ → κ → Outer} (hB : 1 ≤ B)
    (h : ∀ j ≤ m, Treated ν e (F (B^j*r)) (G (B^j*r)) L)
    {x : I → Test r} (hx : Load ν (box r) v (fun i => (x i).val) b K)
    (hv : ∀ i, IsBoundedObservable (v i)) :
    Load ν (box (B^m*r)) v
      (fun i => (Wall.packet e F G (ν := ν) hB (x i) m).val)
      b (expense κ L^(m+1) * K) := by
  induction m with
  | zero =>
    rw [pow_one]
    apply (h 0 le_rfl).load (x := fun i => Wall.advance e F G (ν := ν) hB (x i) 0) _ hv
    exact hx.mono (by rw [pow_zero,one_mul]) le_rfl
  | succ m ih =>
    rw [pow_succ' (expense κ L),mul_assoc]
    apply (h _ le_rfl).load (x := fun i => Wall.advance e F G (ν := ν) hB (x i) (m+1)) _ hv
    simp only [Wall.advance_succ]
    exact (ih fun j hj => h _ (Nat.le_succ_of_le hj)).mono
      (coe_subset.mpr (Critical.Cut.box_subset (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB
        (Nat.le_succ m))))) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
