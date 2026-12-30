module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a diagonal of lattice rows after fixing the continuum
endpoint. Every compact time window of the diagonal has arbitrarily
nearby affordable radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Critical Filter MeasureTheory NonGaussian
open Equator.Window.Pulse
open scoped Topology

private def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private theorem width_mem (n : ℕ) : width n ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨width_pos n,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)⟩

theorem calm_of_nearby {b : ℕ → Length.Band} {t : ℕ → ℝ}
    (h : ∀ n : ℕ, Nearby (b n) (t n) n (1/((n:ℝ)+1))) : Calm b t := by
  intro s δ hd _
  refine ⟨δ,⟨hd,le_rfl⟩,?_⟩
  have ht : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_le_const hd,tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|]
    with n hn hs
  obtain ⟨y,hy,hq⟩ := h n s hs
  refine ⟨y,⟨hy.1,hy.2.trans (add_le_add le_rfl hn)⟩,?_⟩
  exact (sub_le_sub ((ordered (b n) (t n+y)).secant (width_pos n) hd hn) le_rfl).trans
    (hq.trans hn)

def Windows (b : ℕ → Length.Band) (t : ℕ → ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    ∀ R : ℝ, ∀ δ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ j in atTop,
      ∀ᶠ i in U, Nearby (b i) (t i+s j) R δ

theorem windows {b : ℕ → Length.Band} {t e : ℕ → ℝ} {α w C d K : ℝ}
    {U : Ultrafilter ℕ} {M : ℕ → ℕ → ℝ → ℝ}
    (f : Budget b t α w M e) (hU : (U : Filter ℕ) ≤ atTop)
    (a : Rectangle.Strips b C d) (hm : Moving b t U K) (hK : 0 ≤ K) :
    Windows b t :=
  fun _ hs => ⟨U,hU,fun R _ hd => f.nearby hU a hm hK hs R hd⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {η c C : ℝ} {G : ℝ → ℝ} {Y : FieldLaw 2}

def Available (S : LatticeFamily) (X : FieldLaw 2) : Prop :=
  ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing), Reheat.Realization S b a z X →
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop → (∀ n, (a n).val = (Real.exp (t n))⁻¹) →
      Windows b t

theorem diagonal (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hg : Growth η c C) (hc : 0 < c)
    (ho : Orbit P G η) (hY : Y ∈ Infrared.cluster P G)
    (hf : Available S (flow P G 0)) :
    ∃ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (t : ℕ → ℝ),
      Reheat.Realization S b a z Y ∧ Tendsto t atTop atTop ∧
        (∀ n, (a n).val = (Real.exp (t n))⁻¹) ∧ Calm b t := by
  have hp := ho.strict.positive
  obtain ⟨g,hg₀,hd⟩ := zoom_diagonal hS h hT hq hz hl hg ho.strict.gap hc hp
    (s := fun _ => Real.exp 0) (fun _ => Real.exp_pos _) (Y := flow P G 0) tendsto_const_nhds
  choose r hr using fun i => (hg₀ i).exists
  have d := hd r hr
  let t (i : ℕ) := Real.log (u (r i))
  let b (i : ℕ) : Length.Band := ⟨_,d.band i⟩
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (h.strict.tendsto_atTop.comp d.cofinal))
  have hw : Windows b t := hf _ _ _ (d.realization hp) t ht fun n => by
    simp only [zoomMesh,Dilation.mesh,reciprocal,t,Real.exp_zero,inv_one,one_mul,
      Real.exp_log (Nat.cast_pos.mpr (h.pos _))]
  obtain ⟨s,hs,hlim⟩ := ho.realize hY
  obtain ⟨U,hU,hu⟩ := hw s hs
  have hsel (n : ℕ) : ∃ j : ℕ, n ≤ j ∧ ∀ᶠ i in U, Nearby (b i) (t i+s j) n (width n) :=
    ((eventually_ge_atTop n).and (hu n _ (width_mem n))).exists
  choose k hk hki using hsel
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨good,hgood,HD⟩ := zoom_diagonal hS h hT hq hz hl hg ho.strict.gap hc hp
    (s := fun n => Real.exp (s (k n))) (fun _ => Real.exp_pos _) (hlim.1.comp hk')
  choose l hl' hL using fun n =>
    (((d.cofinal.eventually (hgood n)).filter_mono hU).and (hki n)).exists
  have D := HD (r ∘ l) hl'
  refine ⟨_,_,_,fun n => t (l n)+s (k n),D.realization hp,?_,?_,?_⟩
  · have hu' : Tendsto (t ∘ l) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (h.strict.tendsto_atTop.comp D.cofinal))
    exact hu'.atTop_add_atTop (hs.comp hk')
  · intro n
    simp only [zoomMesh,Dilation.mesh,reciprocal,t,Function.comp_apply,
      Real.exp_add,Real.exp_log (Nat.cast_pos.mpr (h.pos _)),mul_inv,mul_comm]
  exact calm_of_nearby hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
