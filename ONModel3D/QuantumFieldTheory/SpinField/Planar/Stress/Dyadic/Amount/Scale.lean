module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Scale

/-!
# Changing units in an affine reading

The factor acquired by each position derivative in the weight is
canceled by the reciprocal factor on the corresponding score. The
diameter cutoff is scaled in the same units as the positions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

namespace Coordinates

variable {I : Type} [Fintype I] {T U : Grid.Table I} {c : ℝ} {v : Point 2}

structure Related (T U : Grid.Table I) (c : ℝ) (v : Point 2) : Prop where
  positive : 0 < c
  root : U.root = T.root
  position : ∀ j, U.pos j = c • T.pos j + v
  signal : U.signal = T.signal
  velocity : ∀ j b a σ, U.velocity j b a σ = Chain.cost c⁻¹ b * T.velocity j b a σ

omit [Fintype I] in
theorem Related.included (h : Related T U c v) (M : ℝ) (n : ℕ) (i : Fin n → I) :
    Grid.Included U (c * M) n i ↔ Grid.Included T M n i := by
  simp only [Grid.Included,h.root,h.position, add_sub_add_right_eq_sub,← smul_sub,
    Geometry.interaction_radius, Geometry.radius_smul h.positive.le,
    mul_le_mul_iff_right₀ h.positive]

theorem Related.mixed (h : Related T U c v) (ν : Grid.Law) (y : I × Fin 2 → ℝ)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Posterior.mixed ν U.signal U.velocity y n i b =
      (c⁻¹ ^ Chain.steps b) * Posterior.mixed ν T.signal T.velocity y n i b := by
  rw [← Chain.cost_prod]
  exact Posterior.relabel_mixed (f := Equiv.refl I) (τ := MeasurableEquiv.refl _)
    (ν := ν) (S := T.signal) (R := U.signal) (V := T.velocity) (W := U.velocity)
    (y := y) (z := y) (a := Chain.cost c⁻¹)
    (MeasurePreserving.id _) (fun j a σ => congrFun (congrFun h.signal (j,a)) σ)
    (fun _ _ => rfl) h.velocity n i b

omit [Fintype I] in
theorem Related.weight (h : Related T U c v) (A : Tensor)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Chain.weight n A (U.pos ∘ i) b =
      c ^ Chain.steps b * Chain.weight n A (T.pos ∘ i) b := by
  rw [show (U.pos ∘ i) = fun j => c • (T.pos ∘ i) j + v from funext fun j => h.position _,
    Chain.weight_translate, Response.Root.dilate_weight]

theorem Related.chain (h : Related T U c v) (ν : Grid.Law) (M : ℝ) (p : Part)
    (y : I × Fin 2 → ℝ) (n : ℕ) :
    Grid.chain ν (c * M) p U y n = Grid.chain ν M p T y n := by
  unfold Grid.chain
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Grid.Included T M n i
  · rw [ite_eq_left ((h.included M n i).mpr hi),ite_eq_left hi]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.weight,h.mixed,mul_mul_mul_comm,← mul_pow,mul_inv_cancel₀ h.positive.ne',
      one_pow,one_mul]
  · rw [ite_eq_right (mt (h.included M n i).mp hi),ite_eq_right hi]

theorem Related.root_eq (h : Related T U c v) (ν : Grid.Law) (M : ℝ) (p : Part) :
    Grid.root ν (c * M) p U = Grid.root ν M p T := by
  have he : Grid.report U = Grid.report T := by
    funext σ ξ i
    rw [Grid.report,Grid.report,h.signal]
  funext σ
  simp only [Grid.root,Grid.strain,he,h.chain]

end Coordinates

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i k : Label}
    {r : ℕ} {S : Finset Label}

theorem survey_related (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label) {S : Finset Label}
    (i : ↥S) :
    Coordinates.Related
      (N.located W ν ω i.val S i.property r (N.point ω))
      (N.survey W ν r ω k S i)
      (N.length i.val.1 / N.length k.1)
      ((N.length k.1)⁻¹ • (N.point ω i - N.point ω k)) := by
  have hi := N.length_pos i.val.1
  have hk := N.length_pos k.1
  refine ⟨div_pos hi hk,rfl,?_,rfl,?_⟩
  · intro j
    change (N.length k.1)⁻¹ • (N.point ω j - N.point ω k) =
      (N.length i.val.1 / N.length k.1) •
        ((N.length i.val.1)⁻¹ • (N.point ω j - N.point ω i)) + _
    rw [smul_smul,show (N.length i.val.1 / N.length k.1) * (N.length i.val.1)⁻¹ =
        (N.length k.1)⁻¹ by field_simp,
      ← smul_add,sub_add_sub_cancel]
  · intro j b a σ
    have hj := N.length_pos j.val.1
    simp only [survey,located,Pi.smul_apply,smul_eq_mul,factor,Chain.cost]
    split
    · field_simp
    · ring

theorem survey_root (ν : Grid.Law) (p : Part) (r : ℕ) (ω : Sample) (k : Label)
    {S : Finset Label} (i : ↥S) :
    Grid.root ν (N.depth k.1) p (N.survey W ν r ω k S i) =
      Grid.root ν (N.depth i.val.1) p
        (N.located W ν ω i.val S i.property r (N.point ω)) := by
  have he := (N.survey_related W ν r ω k i).root_eq ν (N.depth i.val.1) p
  have hi := N.length_pos i.val.1
  have hk := N.length_pos k.1
  rwa [show N.length i.val.1 / N.length k.1 * N.depth i.val.1 = N.depth k.1 by
    unfold depth
    field_simp] at he

theorem mark_channel (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hi : i ∈ N.larger.cut ω k) {j : Label} (hj : j ∈ N.cut ω i)
    (b : Option Posterior.Axis) (a : Fin 2) (σ : SpinConfiguration 2) :
    N.readChannel W ν ω i j b a (moveSpin (N.anchor ω i) σ) =
      W.channel ν r N.k (N.length j.1) ω.1 (N.height ω j) (N.point ω j) b a σ := by
  refine W.channel_translate ?_ (N.weight_local W hj b) a σ
  intro v hv
  have he := N.larger.near (N.larger.mem_cut.mp hi)
  change N.anchor ω i - N.anchor ω k ∈ box N.larger.reach at he
  rw [ha,sub_zero] at he
  have h : v - N.anchor ω i ∈ box N.reach := by
    refine N.weight_local W (ν := ν) hj b _ ?_
    rwa [show embed (N.anchor ω i) = Grid.embed (N.anchor ω i) from rfl,
      W.weight_translate,show N.anchor ω i + (v - N.anchor ω i) = v by abel]
  rw [Critical.mem_box_norm] at he h ⊢
  have h' : (N.reach : ℝ) + N.larger.reach ≤ r := by
    exact_mod_cast (by have := N.larger_reach; omega : N.reach + N.larger.reach ≤ r)
  linarith [norm_le_norm_sub_add v (N.anchor ω i)]

theorem read_survey (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hi : i ∈ N.larger.cut ω k)
    (hs : S ⊆ N.cut ω i) (hi' : i ∈ S) :
    N.read W ν p ω i S =
      Grid.centered ν (Grid.root ν (N.depth k.1) p (N.survey W ν r ω k S ⟨i,hi'⟩)) := by
  rw [N.survey_root]
  funext σ
  rw [read,dite_eq_left hi']
  refine Posterior.centered_translate (U := N.table W ν ω i S hi')
    (T := N.located W ν ω i S hi' r (N.point ω)) hν (N.anchor ω i) (Equiv.refl ↥S) rfl
    (fun _ => rfl) (fun j a τ => N.mark_channel W hr ha hi (hs j.property) none a τ)
    ?_ (N.depth i.1) p σ
  intro j b a τ
  exact congrArg (fun x : ℝ => N.factor i j b • x)
    (N.mark_channel W hr ha hi (hs j.property) (some b) a τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
