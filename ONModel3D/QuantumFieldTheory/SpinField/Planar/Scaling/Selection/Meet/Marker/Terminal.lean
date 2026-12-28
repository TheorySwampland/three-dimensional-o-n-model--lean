module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Bound
import Mathlib.Tactic.Linarith

/-! The conditional last-ring readings on the sphere law supply the
stationary half of the mixed terminal table comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory WordJet

variable {Ω : Type*} {t : Table} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : Ω → t.Ω} {V : t.I → Ω → ℝ} {B : ℝ}

/-- The finite terminal atoms are read from the same sample as the
sphere predictions, with no independence assumption between the rings. -/
structure Record (μ : Measure Ω) (t : Table) (q : Ω → t.Ω) : Prop where
  support : ∀ᵐ x ∂μ, q x ∈ t.atoms
  atoms : ∀ u ∈ t.atoms, MeasurableSet {x | q x = u}
  law : ∀ u ∈ t.atoms, μ.real {x | q x = u} = t.p u

variable [IsFiniteMeasure μ]

theorem Record.integral (h : Record μ t q) (G : t.Ω → ℝ) :
    (∫ x, G (q x) ∂μ) = ∑ u ∈ t.atoms, t.p u * G u := by
  classical
  let f (u : t.Ω) := Set.indicator {x | q x = u} (fun _ => G u)
  have he : (fun x => G (q x)) =ᵐ[μ] fun x => ∑ u ∈ t.atoms, f u x := by
    filter_upwards [h.support] with x hx
    simp only [f, Set.indicator, Set.mem_ofPred_eq, sum_ite_eq, hx, ite_true]
  have hi (u : t.Ω) (hu : u ∈ t.atoms) : Integrable (f u) μ :=
    (integrable_const _).indicator (h.atoms u hu)
  rw [integral_congr_ae he, integral_finsetSum t.atoms hi]
  refine sum_congr rfl fun u hu => ?_
  unfold f
  rw [integral_indicator (h.atoms u hu), setIntegral_const,
    h.law u hu, smul_eq_mul]

/-- Each finite forecast is the corresponding conditional prediction. -/
def Reads (μ : Measure Ω) (t : Table) (q : Ω → t.Ω) (V : t.I → Ω → ℝ) : Prop :=
  ∀ i ∈ t.legs, (fun x => (t.leg (q x) i).F) =ᵐ[μ] V i

omit [IsFiniteMeasure μ] in
theorem Reads.word (h : Reads μ t q V) {S : Finset t.I} (hs : S ⊆ t.legs) :
    (fun x => ∏ i ∈ S, (t.leg (q x) i).F) =ᵐ[μ] Marker.word S V := by
  filter_upwards [(eventually_all_finset S).mpr fun i hi => h i (hs hi)] with x hx
  exact prod_congr rfl hx

theorem Record.prediction (h : Record μ t q) (hr : Reads μ t q V) :
    t.prediction = ∫ x, word t.legs V x ∂μ :=
  (h.integral t.target).symm.trans (integral_congr_ae (hr.word Subset.rfl))

theorem Record.subword (h : Record μ t q) (hr : Reads μ t q V)
    (hb : ∀ S ⊆ t.legs, (∫ x, word S V x ^ 2 ∂μ) ≤ (B ^ S.card) ^ 2) :
    Subword t.atoms t.p t.legs (fun u i => (t.leg u i).F) B := by
  intro S hs
  refine le_trans ?_ (hb S hs)
  rw [← h.integral (fun u => (∏ i ∈ S, (t.leg u i).F) ^ 2)]
  exact le_of_eq (integral_congr_ae ((hr.word hs).mono fun _ hx => congrArg (· ^ 2) hx))

variable {Y O : t.I → MeasurableSpace Ω} {K δ : ℝ}

/-- Supply the exact second-moment interface required by the mixed
word calculation. No comparison of the laws on bad atoms is made. -/
theorem Record.second (h : Record μ t q) (hr : Reads μ t q (predict μ Y V))
    (hg : Ring μ Y O V K δ) (hb : 1 ≤ B)
    (he : t.legs.card * (δ * (K ^ t.legs.card) ^ 2) ≤ 1)
    (hs : ∀ S ⊆ t.legs, Second μ (word S V) (B ^ S.card))
    (ha : Subword t.atoms t.q t.legs
      (fun x i => |PowerSeries.coeff 0 (t.leg x i).f|) (2*B)) :
    t.Second (2*B) := by
  classical
  exact ⟨by linarith only [hb], ha,
    h.subword hr (hg.subword hb he hs) _ Subset.rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
