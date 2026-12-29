module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Definition

/-! Transfer the conditional estimate on the joint sample back to
the actual normalized outputs. The near record can grow with the
volume and the remote factor need only be square-integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

abbrev extendedInfo (A : Type) [MeasurableSpace A] (r n j N : ℕ) :
    MeasurableSpace ((Site → A) × (Site → A)) :=
  MeasurableSpace.comap (extended r n j N) inferInstance

def defect (e : Estimates hk) (n j : ℕ) (f g : regular hk) :=
  finite_step e (box j) (times f g) -
    times (finite_step e (box n) f) (finite_step e (box j) g)

variable {f g : regular hk} {V : Finset Site}

theorem supported_ae (hc : Mixing.Interior K) (e : Estimates hk) (n : ℕ)
    (hf : Supported V f) :
    ⇑(finite_step e (box n) f).val ∘ Prod.snd =ᵐ[paired hc q]
      (paired hc q)[⇑f.val ∘ Prod.fst | windowInfo A n] := by
  obtain ⟨k,hk⟩ := cubes.cover V
  have hv : V ⊆ box k := hk.trans (cubes.increase (Nat.le_succ k))
  obtain ⟨a,ha⟩ := (hf.mono hv).word
  exact finite_ae hc e n (a := a) ha

theorem defect_ae (hc : Mixing.Interior K) (e : Estimates hk) (n j : ℕ)
    {U : Finset Site} (hf : Supported V f) (hg : Supported U g) :
    let μ := paired hc q
    let F := ⇑f.val ∘ (Prod.fst : (Site → A) × (Site → A) → Site → A)
    let G := ⇑g.val ∘ (Prod.fst : (Site → A) × (Site → A) → Site → A)
    ⇑(defect e n j f g).val ∘ Prod.snd =ᵐ[μ]
      μ[F*G | windowInfo A j] - μ[F | windowInfo A n] * μ[G | windowInfo A j] := by
  intro μ F G
  have hfg := (hf.mono (Finset.subset_union_left (s₁ := V) (s₂ := U))).times
    (hg.mono Finset.subset_union_right)
  have ht : ⇑(times f g).val ∘ Prod.fst =ᵐ[μ] F*G :=
    (first hc q).quasiMeasurePreserving.ae_eq_comp (times_ae f g)
  let Z := finite_step e (box j) (times f g)
  let H := finite_step e (box n) f
  let Y := finite_step e (box j) g
  have hs := (second hc hk).quasiMeasurePreserving
  refine (hs.ae_eq_comp (Lp.coeFn_sub Z.val (times H Y).val)).trans ?_
  exact EventuallyEq.sub ((supported_ae hc e j hfg).trans (condExp_congr_ae ht))
    ((hs.ae_eq_comp (times_ae H Y)).trans
      ((supported_ae hc e n hf).mul (supported_ae hc e j hg)))

theorem defect_bound (hc : Mixing.Interior K) (e : Estimates hk) (n j N : ℕ)
    (hf : Supported V f) {U : Finset Site} (hg : Supported U g)
    (hn : windowInfo A n ≤ windowInfo A j)
    (hv : AEStronglyMeasurable[extendedInfo A r n j N] (⇑g.val ∘ Prod.fst) (paired hc q))
    {T δ : ℝ} (hT : 0 < T) (hd : 0 ≤ δ)
    (h : let μ := paired hc q
         let H := cut T ∘ ⇑f.val ∘ (Prod.fst : (Site → A) × (Site → A) → Site → A)
         (∫ x, |(μ[H | extendedInfo A r n j N]) x - (μ[H | windowInfo A n]) x|^2 ∂μ) ≤ δ^2) :
    moment 1 (defect e n j f g) ≤ (δ + 2 * (T⁻¹ * moment 4 f ^ 2)) * moment 2 g := by
  have hp := first hc q
  have h₁ := (Lp.memLp f.val).comp_measurePreserving hp
  have h₂ := (Lp.memLp g.val).comp_measurePreserving hp
  have h₄ := (four f).comp_measurePreserving hp
  have hj : windowInfo A j ≤ extendedInfo A r n j N :=
    (comap_measurable (extended (H := A) (A := A) r n j N)).fst.comap_le
  have h₀ := factor_cost h₁ h₂ hn hj (extended_measurable r n j N).comap_le hv
  have ht := cut_projection h₄ ((Lp.stronglyMeasurable f.val).measurable.comp measurable_fst)
    hT hd h
  unfold moment
  rw [Nat.cast_one,← moment_map (second hc hk) (Lp.memLp _).aestronglyMeasurable,
    moment_congr (defect_ae hc e n j hf hg)]
  refine h₀.trans ?_
  simp only [Nat.cast_ofNat]
  rw [← moment_map hp (Lp.memLp f.val).aestronglyMeasurable,
    ← moment_map hp (Lp.memLp g.val).aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_right ht lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
