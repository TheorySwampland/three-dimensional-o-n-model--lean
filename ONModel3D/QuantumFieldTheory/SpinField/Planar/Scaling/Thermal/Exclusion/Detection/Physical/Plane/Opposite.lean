module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Place
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallSource

/-! Opposite preparations for every intermediate wall. The exchanged
and normalized law has the same vanishing events as the original law
on any observation table, also along finer filters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation
open scoped Classical Topology

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {t : ℝ} {L : Filter (ℕ × ι)}

def pairs (Y : H.Family C R) (k : Label Γ) (m : ℕ) (z : ℕ × ι) (a : Γ) :=
  exchange (H.experiments Y k m z a)

def height (t : ℝ) (n : ℕ) : ℕ := ⌊t * n⌋₊ + 1

def cube (m n : ℕ) := box (3 * (2^m * n))

theorem Ready.opposite (hr : Ready Y k m) (hn : Tendsto N l atTop) (ht : 0 < t)
    (hm : 2*t < Axial.far m) (hl : L ≤ atTop.curry l) :
    Patch.Opposite L (fun _ => 2) (fun z => height t (N z.2)) (pairs Y k m) := by
  constructor
  · intro z
    let p := H.experiments Y k m z 0
    obtain ⟨h₁,h₂⟩ := ordinary Y k m z
    have he : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X :=
      ⟨p,h₁.trans h₂.symm,h₂.trans h₁.symm⟩
    change (exchange p).X = 1 ∧ (exchange p).Y = 1
    rw [exchange,dite_eq_left he]
    exact ⟨he.choose_spec.1.trans h₂,he.choose_spec.2.trans h₁⟩
  · intro a
    apply Eventually.filter_mono hl
    filter_upwards [hr.spans hn ht hm a,Cross.geometry hn ht hm] with z hz hx
    obtain ⟨_,h₁,h₂⟩ := hx
    exact hz.sides (a := height t (N z.2)) (by unfold height; omega) (by unfold height; omega)
  · intro a
    refine ⟨1/2,by norm_num,Eventually.filter_mono hl ?_⟩
    simp only [pairs,exchange_measure]
    exact (hr.mass hn a).eventually_const_le (by norm_num)
  intro a b hb
  refine ((hr.mixed hn a b hb).mono_left hl).congr' (Eventually.filter_mono hl ?_)
  filter_upwards [hr.spans hn ht hm a,hr.spans hn ht hm b] with z ha hb'
  simp only [pairs,ha.exchange_eq.2,hb'.exchange_eq.1]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem Ready.cube (hr : Ready Y k m) (hn : Tendsto N l atTop) (ht : 0 < t)
    (hm : 2*t < Axial.far m) (hl : L ≤ atTop.curry l) (a : Γ) :
    ∀ᶠ z in L, DependsOn (pairs Y k m z a).source (cube m (N z.2) : Set Site) := by
  filter_upwards [(hr.spans hn ht hm a).filter_mono hl] with z hz
  rw [pairs,exchange_source]
  exact hz.source

theorem Ready.mutual (hr : Ready Y k m) (hn : Tendsto N l atTop) (hl : L ≤ atTop.curry l)
    (W : ℕ × ι → Set Site) (a : Γ) :
    Patch.Mutual L W (fun z => (fieldMeasure (H.experiments Y k m z a)).toMeasure)
      (fun z => (Patch.inserted (pairs Y k m) z a).toMeasure) := by
  let μ := fun z => fieldMeasure (H.experiments Y k m z a)
  have ht : Tendsto (fun z => ((μ z).mass : ℝ)) L (𝓝 1) := (hr.mass hn a).mono_left hl
  have he : Patch.Mutual L W (fun z => (μ z).toMeasure) (fun z => (μ z).toMeasure) :=
    .same (.of_forall fun _ _ _ _ => rfl)
  simp only [Patch.inserted,pairs,exchange_measure]
  refine ⟨he.1.normalize (ρ := μ) (m := 1/2) (by norm_num)
    (ht.eventually_const_le (by norm_num)),?_⟩
  let : Nonempty Patch.Spin := nonempty_of_isProbabilityMeasure vacuum
  intro ε hε
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [ht.eventually_const_lt (show (0:ℝ) < 1 by norm_num),
    ht.eventually_le_const (show (1:ℝ) < 2 by norm_num)] with z hz hz' X _ _ hx
  change (∫ σ, X σ ∂(Patch.normalizedLaw (μ z)).toMeasure) < _ at hx
  rw [Patch.normalizedLaw,(μ z).toMeasure_normalize_eq_of_ne_zero (Patch.mass_positive hz),
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_inv,smul_eq_mul,
    inv_mul_lt_iff₀ hz] at hx
  exact hx.trans_le ((mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ ε/2)).trans_eq
    (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane
end
