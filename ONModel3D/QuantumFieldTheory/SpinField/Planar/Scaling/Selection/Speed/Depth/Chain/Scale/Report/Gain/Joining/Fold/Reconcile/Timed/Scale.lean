module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Rate

/-! Select the price and decay rates before the physical measurement. The unmeasured legs are allowed to use the unaltered word functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Critical Filter Finset Network Reference Real WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words code fill)
open Magnetic.Word.Geometry (Ready Margin)
open Rebase (price probeAt)
open Magnetic.Word.Layer (chart load)
open Meet.Weight (actual threshold)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {m k s j s' l : ℕ} {g : Filter ℕ} {N : ℕ → ℕ} {Z w J : ℕ → ℝ}
    {ε β C D K c H C₀ η μ σ δ : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {T : FormalMultilinearSeries ℝ X X}

local notation "P" => Endpoint.length F + Endpoint.length F

def Scale (g : Filter ℕ) (N : ℕ → ℕ) (Z : ℕ → ℝ)
    (m k : ℕ) (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (ε β : ℝ)
    (V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) : Prop :=
  ∃ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∃ μ > (0:ℝ), ∃ σ > (0:ℝ), ∃ L : ℕ,
    (∀ l ≥ L, ∀ j : ℕ, l ≤ j → ∀ d : ℝ, d ≤ exp (η*l) →
      d*(exp (-1*l) + exp (-δ*l)) + exp (-1*j) ≤ exp (-(4*σ)*l)) ∧
    ∀ᶠ s in g, ∀ t : F.Tone, F.size t ≤ Z s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), L ≤ j →
        Substitution.Controls m k (P) lab U p s j b t ε (exp (-1*j)) (exp (-δ*j)) ∧
        Perturb.Response p b ε β V s j t k η μ σ

set_option maxHeartbeats 1300000 in
theorem scale {r₁ : ℕ → F.Tone → ℝ} (h : Contact.Ordinary g F b Z N p r₁ ε D K c)
    (hc : 0 < c) (hp : ∀ s j w, Arm.Graded (p s j w))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hm : Margin ε b.inner b.outer)
    (hs : Arm.Stage g F Z N (Short.read b.unit b.base b.left b.right p) r a C₀ H)
    (hr : Meet.Weight.Room g w Z N)
    (hm' : Layer.Matches g (chart F) Z N
      (Layer.weigh F β (Arm.layers (Short.read b.unit b.base b.left b.right p))) v C₀)
    (hz : Layer.Records g F β Z r z)
    (hu : ∃ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ L : ℕ, ∀ᶠ s in g, ∀ t : F.Tone, F.size t ≤ Z s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), L ≤ j →
        Substitution.Controls m k (P) lab U p s j b t ε (exp (-1*j)) (exp (-δ*j))) :
    Scale g N Z m k lab U p b ε β (Magnetic.raw (chart F) z Z N v) := by
  obtain ⟨D₀,h₀,δ,hδ,L,hv⟩ := hu
  obtain ⟨σ,hσ,h₁,h₂,h₃⟩ := Substitution.small hc hδ
  obtain ⟨L₁,hL⟩ := eventually_atTop.1 (Substitution.rate hσ h₂ h₃)
  obtain ⟨D₁,_,η,hη,μ,hμ,he⟩ := Perturb.response h hp hA hB hm hσ h₁ hs hr hm' hz k
  refine ⟨max D₀ D₁,h₀.trans (le_max_left ..),δ,hδ,min η σ,lt_min hη hσ,
    μ,hμ,σ,hσ,max L L₁,?_,?_⟩
  · intro l hl j hj d hd
    exact hL l ((le_max_right ..).trans hl) j hj d
      (hd.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg l))))
  filter_upwards [hv,he] with s hu' he' t ht j hj hl
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  refine ⟨hu' t ht j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_left ..)).trans ha,hb⟩) ((le_max_left ..).trans hl),?_⟩
  intro T hT hp'
  exact he' t ht j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_right ..)).trans ha,hb⟩) T hT
    (hp'.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg j))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
