module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume

/-! Add finite costs for arbitrary prefix choices by first finding
measurable upper bounds. In particular the choice of a successful
pair or of a large cell can be made separately at each prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open scoped ENNReal

variable {Ω I E : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Paid (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ g : Ω → ℝ≥0∞, Measurable g ∧
    (∀ᵐ ω ∂μ, ENNReal.ofReal (f ω) ≤ g ω) ∧
    (∫⁻ ω, g ω ∂μ) ≤ ENNReal.ofReal C

namespace Paid

variable {f g : Ω → ℝ} {C D t : ℝ}

theorem bound (h : Paid μ f C) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal C := by
  obtain ⟨_,_,_,hu,hb⟩ := h
  exact (lintegral_mono_ae hu).trans hb

theorem mono (h : Paid μ f C) (hfg : ∀ᵐ ω ∂μ, g ω ≤ f ω) (hC : C ≤ D) :
    Paid μ g D := by
  obtain ⟨hc,Z,hZ,hu,hb⟩ := h
  refine ⟨hc.trans hC,Z,hZ,?_,hb.trans (ENNReal.ofReal_le_ofReal hC)⟩
  filter_upwards [hfg,hu] with ω h₁ h₂
  exact (ENNReal.ofReal_le_ofReal h₁).trans h₂

theorem scale (h : Paid μ f C) (ht : 0 ≤ t) :
    Paid μ (fun ω => t * f ω) (t*C) := by
  obtain ⟨hc,Z,hZ,hu,hb⟩ := h
  refine ⟨mul_nonneg ht hc,fun ω => ENNReal.ofReal t * Z ω,hZ.const_mul _,?_,?_⟩
  · filter_upwards [hu] with ω hω
    rw [ENNReal.ofReal_mul ht]
    exact mul_le_mul_right hω _
  rw [lintegral_const_mul _ hZ,ENNReal.ofReal_mul ht]
  exact mul_le_mul_right hb _

theorem add (h : Paid μ f C) (h' : Paid μ g D) :
    Paid μ (fun ω => f ω + g ω) (C+D) := by
  obtain ⟨hc,Z,hZ,hu,hb⟩ := h
  obtain ⟨hd,W,hW,hv,hw⟩ := h'
  refine ⟨add_nonneg hc hd,fun ω => Z ω + W ω,hZ.add hW,?_,?_⟩
  · filter_upwards [hu,hv] with ω h₁ h₂
    exact ENNReal.ofReal_add_le.trans (add_le_add h₁ h₂)
  rw [lintegral_add_left hZ,ENNReal.ofReal_add hc hd]
  exact add_le_add hb hw

theorem sum {α : Type} (T : Finset α) {b : α → Ω → ℝ} {c : α → ℝ}
    (hb : ∀ i ∈ T, Paid μ (b i) (c i)) :
    Paid μ (fun ω => ∑ i ∈ T, b i ω) (∑ i ∈ T, c i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨le_rfl,fun _ => 0,measurable_const,by simp,by simp⟩
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hb i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)))

end Paid

variable [Fintype I] [Fintype E] [DecidableEq I]
    {G : Bridge.Graph I E} {q : I → ℝ} {y : I} {a : Ω → I} {p : Ω → I → ℝ}

theorem Dominated.read (h : Dominated G q y μ a p) (hq : 0 ≤ q)
    (b : I) {F : (I → ℝ) → ℝ} (hf : Continuous F)
    (hn : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    Paid μ (fun ω => see G (p ω) (a ω) b F) (see G q y b F) := by
  let f (r : I → ℝ) := ENNReal.ofReal (F r)
  have hm : Measurable f := hf.measurable.ennreal_ofReal
  let Z (ω : Ω) := Bridge.Marked.total G (p ω) (a ω) b f
  have hZ : Measurable Z := by
    have he : Z = fun ω => ∑ i, if a ω = i then Bridge.Marked.total G (p ω) i b f else 0 := by
      funext ω
      simp [Z]
    rw [he]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite (h.vertex i) ?_ measurable_const
    have hp : Measurable (fun ω => Bridge.initial (p ω)) :=
      Measurable.of_eval fun _ => h.radii
    exact (Bridge.Marked.total_measurable G i b hm).comp hp
  have he : Z =ᵐ[μ] fun ω => ENNReal.ofReal (see G (p ω) (a ω) b F) := by
    filter_upwards [h.inside] with ω hr
    unfold Z
    rw [Bridge.Marked.law_total G _ _ _ hm,see,
      ofReal_integral_eq_lintegral_ofReal (Bridge.Chain.integrable_end G hr.1 _ _ hf)
        ((Bridge.Marked.law_bound G _ _ hr.1).mono fun _ hh => hn _ hh.1 (hh.2.trans hr.2))]
  refine ⟨integral_nonneg_of_ae ((Bridge.Marked.law_bound G y b hq).mono
    fun _ ht => hn _ ht.1 ht.2),Z,hZ,he.mono (fun _ hω => hω.ge),?_⟩
  exact (lintegral_congr_ae he).trans_le (h.bound b F hf hn)

theorem Dominated.leg (h : Dominated G q y μ a p) (hq : 0 ≤ q) (b : I) :
    Paid μ (fun ω => Bridge.response G (p ω) (a ω) b) (Bridge.response G q y b) := by
  have h₀ := h.read hq b (F := fun _ => 1) continuous_const (fun _ _ _ => zero_le_one)
  rw [Bridge.Chain.see_const G hq,mul_one] at h₀
  refine h₀.mono ?_ le_rfl
  filter_upwards [h.inside] with ω hω
  rw [Bridge.Chain.see_const G hω.1,mul_one]

theorem Dominated.point (h : Dominated G q y μ a p) (hq : 0 ≤ q) (b i : I) :
    Paid μ (fun ω => Bridge.pairResponse G (p ω) (a ω) b i)
      (Bridge.pairResponse G q y b i) := by
  have h₀ := h.read hq b (F := fun r => q i-r i)
    (continuous_const.sub (continuous_apply _)) (fun _ _ hr => sub_nonneg.mpr (hr i))
  refine (h₀.scale zero_le_two).mono ?_ ?_
  · filter_upwards [h.inside] with ω hω
    have he := Bridge.Chain.see_mono G hω.1 (a ω) b
      (F := fun r => p ω i-r i) (H := fun r => q i-r i)
      (continuous_const.sub (continuous_apply _)) (continuous_const.sub (continuous_apply _))
      (fun r _ _ => sub_le_sub (hω.2 i) (le_refl (r i)))
    unfold see at he ⊢
    rw [Bridge.Chain.time_law G hω.1] at he
    linarith only [he]
  · unfold see
    rw [Bridge.Chain.time_law G hq]
    linarith

theorem Dominated.drop (h : Dominated G q y μ a p) (hq : 0 ≤ q) (b i j : I) :
    Paid μ (fun ω => Bridge.response G (p ω) (a ω) b *
      (Bridge.response G q i j - Bridge.response G (p ω) i j))
    ((Bridge.response G q y i * Bridge.response G q b j +
      Bridge.response G q y j * Bridge.response G q b i) / 2) := by
  have hc := Bridge.continuous_response G i j
  have hb := h.read hq b (F := fun r => Bridge.response G q i j - Bridge.response G r i j)
    (continuous_const.sub hc) (fun _ _ hr => sub_nonneg.mpr (Bridge.response_mono G hr _ _))
  refine hb.mono ?_ ?_
  · filter_upwards [h.inside] with ω hω
    rw [← Bridge.Chain.see_const G hω.1]
    exact Bridge.Chain.see_mono G hω.1 _ _ continuous_const (continuous_const.sub hc)
      fun r _ hr => sub_le_sub le_rfl (Bridge.response_mono G hr i j)
  rw [Bridge.Chain.see_sub G hq _ _ continuous_const hc,Bridge.Chain.see_const G hq]
  unfold see
  linarith only [Bridge.Chain.Adaptive.loss_pair G hq y b i j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
