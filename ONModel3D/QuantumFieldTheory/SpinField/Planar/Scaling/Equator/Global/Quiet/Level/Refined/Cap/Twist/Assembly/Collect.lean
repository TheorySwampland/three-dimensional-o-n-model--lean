module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Limit

/-! Choose representatives for the two principal entries only
after constructing the common finite tables. Early indices need
no conditions and do not affect either limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Cap.Row (self)
open Cap.Local (response)
open Twist.Price (Actual Bounded Projected)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} {u κ t' r i o d C : ℝ} {k N : ℕ}

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    {U : Motion H} {V : ℕ → ℕ → Motion H} {e : ℝ} {δ₀ i₀ o₀ R₀ : Bool → ℝ}

theorem collect (m : Mesh.Input M Ω) (f : Reservoir.Charts M Ω U K e)
    (w : ∀ b, Pair M κ 0 (radius u b) (δ₀ b) (i₀ b) (o₀ b)) (hR : ∀ b, o₀ b < R₀ b)
    (ht : t' ∈ Ioo (1:ℝ) 2) (ha : ∀ b, Select.Aligned κ t' (ball 0 (radius u b)))
    (h : ∀ b, Cyclic (M (ball 0 (R₀ b))) Ω)
    (v : ∀ b, Cyclic (M (ball 0 (R₀ b))).commutant Ω)
    (q : Reading D Ω J l p)
    {F : ℕ → Book.Index k N → H → ℝ}
    (hp : ∀ᶠ n in atTop, Panel M K q V k N u d C (F n))
    (hw : ∀ᶠ n in atTop, ∀ b : Bool, ∃ y,
      Actual (h b) (v b) (F n (.inl b)) y ∧
      Series.Sample (h b) (v b) M κ (step t' n) (ball 0 (radius u b)) (Window.ring 0 (i₀ b) (o₀ b))
        (M (ball 0 (i₀ b))) (M (ball 0 (radius u b))) (M (ball 0 (o₀ b))) y) :
    Table M K q V k N u d C κ i₀ o₀ R₀ h v := by
  classical
  let Test (b : Bool) (n : ℕ) (y : H) :=
    Actual (h b) (v b) (F n (.inl b)) y ∧
      Series.Sample (h b) (v b) M κ (step t' n) (ball 0 (radius u b)) (Window.ring 0 (i₀ b) (o₀ b))
        (M (ball 0 (i₀ b))) (M (ball 0 (radius u b))) (M (ball 0 (o₀ b))) y
  let W (b : Bool) (n : ℕ) := Classical.epsilon (Test b n)
  have hh (b : Bool) : ∀ᶠ n in atTop, Test b n (W b n) :=
    hw.mono fun _ hn => Classical.epsilon_spec (hn b)
  have he (b : Bool) := limit m f (w b) (hR b) (zero_lt_one.trans ht.1) (ha b)
    (h b) (v b) (F := fun n => F n (.inl b)) (W := W b) (hh b)
  choose z hz using he
  exact ⟨t',ht,F,W,z,hz,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
