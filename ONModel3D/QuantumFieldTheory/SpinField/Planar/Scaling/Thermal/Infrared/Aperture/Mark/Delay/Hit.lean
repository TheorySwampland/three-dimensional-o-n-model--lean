module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Hit

/-! Aggregate all bridge hits at an arbitrary positive endpoint
margin. Replay is used before any restriction on the free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Contact (unit word clock around around_card cube_upper Leg Admitted Table nearby_of_admitted space)
open Length (ends)
open Qualification (amplitude)

variable {V : Annulus} {B i j N : ℕ} {K U : ℝ}

def hit (N i : ℕ) (z : Site) (e : Site × Site) : ℝ≥0∞ :=
  ∑' w : List ↥(box N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
    then word (Length.in_band τ.property).1.le N e w else 0

theorem hit_le (N i : ℕ) (z : Site) (e : Site × Site) :
    hit τ N i z e ≤ ∑' w, word (Length.in_band τ.property).1.le N e w := by
  refine tsum_le_tsum fun w => ?_
  split <;> simp

theorem hit_eq {N : ℕ} (i : ℕ) (z : Site) (a b : ↥(box N)) :
    hit τ N i z (a.val,b.val) =
      ∑' w : List ↥(box N), if ∃ x ∈ w, x.val-z ∈ box (2^i)
        then Bridge.ordinary (freeGraph (Length.in_band τ.property).1.le (box N)) 1 a b w else 0 := by
  simp only [hit,word,dite_eq_left (And.intro a.property b.property)]

private theorem tested
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hi : i + V.L ≤ j) (ho : Occupation τ V U N j)
    (hr : ∀ z, Replay τ V K N i j z (B * (2:ℝ)^i)) (z : Site) :
    ENNReal.ofReal (unit ν j) * (∑ e ∈ ends V.a V.A j z, hit τ N i z e) *
      ENNReal.ofReal (amplitude ν (2^i)) ≤
        ENNReal.ofReal (K * 21^3 * U * amplitude ν (2^j)) := by
  let P (u : Leg N) := Contact.visit V.a V.A j (2^i) z u = 1
  have hv := hr z (fun _ => True)
  simp only [and_true] at hv
  have he (x : Site) (hx : x ∈ around z (10*2^i)) :
      (marked τ N j x).read (Admitted V j z) ≤ U * amplitude ν (2^j) :=
    ((marked τ N j x).read_le fun _ hu => nearby_of_admitted hu hx (space hm hi)).trans (ho x)
  have hh := hv.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ he) hK)
  rw [nsmul_eq_mul,around_card] at hh
  have hc : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have h := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h ⊢
    exact h
  have hq := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (mul_nonneg hU ((Length.Return.Active.band τ).amplitude_pos _).le)) hK)
  have hu : amplitude ν (2^i) * (ordinary τ N j).read P ≤ K * 21^3 * U * amplitude ν (2^j) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^i)^3)
    rw [← mul_assoc,← clock]
    exact hq.trans_eq (by ring)
  have hw := ENNReal.ofReal_le_ofReal hu
  have ht := hit_row τ V N i j z 0 (fun _ => True)
  simp only [and_true] at ht
  rw [Table.read_scale _ _ ((Length.Return.Active.band τ).amplitude_pos _).le] at hw
  unfold P at hw
  rw [ht,mul_comm] at hw
  exact hw


theorem hit_bound (h : Bounds) (a A : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ τ : Length.Band, ∀ i j : ℕ, i+L ≤ j →
    (2:ℝ)^j * m τ ≤ 1 → ∀ᶠ N in atTop, ∀ z : Site,
      ENNReal.ofReal (unit (XY.freeState τ) j) * (∑ e ∈ ends a A j z, hit τ N i z e) *
        ENNReal.ofReal (amplitude (XY.freeState τ) (2^i)) ≤
          ENNReal.ofReal (C * amplitude (XY.freeState τ) (2^j)) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (20/a) one_lt_two
  have hm := ((div_lt_iff₀' ha).mp hL).le
  let V : Annulus := ⟨0,a,A,L,(by norm_num : (1:ℝ) ≤ 20).trans hm⟩
  have hg : Reheat.Growth h.η h.C⁻¹ h.C := by
    intro β hb r t hr hrt hmt
    obtain ⟨hl,hu,_⟩ := h.powers β hb r t hr hrt hmt
    have hp := Length.positive (Length.in_band hb) r
    exact ⟨(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hu⟩
  obtain ⟨U,hU,ho⟩ := occupation (V := V) h.density h.hc hg (inv_pos.mpr h.hC) h.hη h.hη' hm
  have hK := h.hK
  refine ⟨h.K * 21^3 * U,by positivity,L,fun b i j hi hw => ?_⟩
  filter_upwards [retain b (V := V) hK.le h.hit hm hi hw] with N hr
  exact tested b (V := V) (B := 11) (i := i) (j := j) hm hK.le hU.le hi
    (ho b j (show L ≤ j by omega) hw N) (by simpa using hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
