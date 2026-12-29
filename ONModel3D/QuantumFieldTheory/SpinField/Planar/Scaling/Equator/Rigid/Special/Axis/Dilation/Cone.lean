module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Heater
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Speed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both light cones have a standard vacuum. On heated local vectors their
generators are the scaled differences of two double cones of equal radius,
with any distance of the centers that keeps the localization region inside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge
open UniqueCFT.Diamond (LongLine symmetricPart separates_expectation)
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Cone (HasCap AxisHeights)
open UniqueCFT.Entropy.Sector UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Modular.Sector (DiskLaw)
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t p r s L : ℝ} {x : E}

theorem hasCap_congr {f g : ℝ → ℝ} {b : ℝ} (h : HasCap f t b) (he : ∀ a, t ≤ a → g a = f a) :
    HasCap g t b := by
  intro ht
  obtain ⟨h₁,h₂,h₃⟩ := h ht
  refine ⟨h₁.congr ht (fun a ha => (he a ha).symm) rfl, ?_, ?_⟩
  · intro u hu v hv huv
    rw [he u hu, he v hv]
    exact h₂ hu hv huv
  · intro a ha
    exact (h₃ a ha).congr (fun u hu => he u hu.1) (he a ha)

theorem heights_congr {q : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} (h : AxisHeights L p q f)
    (he : ∀ s a, L < a → g s a = f s a) : AxisHeights L p q g :=
  ⟨h.base, h.positive, fun s t ht => hasCap_congr (h.forward s t ht)
    fun _ ha => he _ _ (ht.trans_le ha), fun s t ht => hasCap_congr (h.backward s t ht)
    fun _ ha => he _ _ (ht.trans_le ha)⟩

/-- Reversal of time exchanges the two ends. -/
theorem heights_reverse {q : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (h : AxisHeights L p q f) :
    AxisHeights L p (fun s => q (-s)) (fun s a => f (-s-a) a) := by
  refine ⟨h.base, fun s => h.positive _, fun s t ht => ?_, fun s t ht => ?_⟩
  · have hh := h.backward (-s) t ht
    simpa only [show -s - t = -(s+t) by ring] using hh
  · have hh := h.forward (-s) t ht
    rw [show -s + t = -(s-t) by ring] at hh
    refine hasCap_congr hh fun a _ => ?_
    rw [show -(s-a)-a = -s by ring]

/-- A double cone centered at time s. -/
theorem ball_tip (s : ℝ) (hr : 0 < r) : Dilation.ball s r = tip (s-r) (2*r) := by
  ext q
  rw [mem_tip (by linarith)]
  obtain ⟨w,rfl⟩ : ∃ w, w + s • unit = q := ⟨q - s • unit, sub_add_cancel _ _⟩
  have h₁ : position (w + s • unit) = position w := by
    apply Complex.ext <;> simp [position, unit]
    ring
  have h₂ : time (w + s • unit) = time w + s := by simp [time, unit]; ring
  have hm : w + s • unit ∈ Dilation.ball s r ↔ ‖position w‖ + |time w| < r := by
    constructor
    · rintro ⟨u,hu,he⟩
      rw [add_right_cancel he] at hu
      exact hu
    · exact fun h => ⟨w, h, rfl⟩
  rw [hm, h₁, h₂, ← lt_sub_iff_add_lt', abs_lt]
  constructor
  · rintro ⟨h₃,h₄⟩
    constructor <;> linarith
  · rintro ⟨h₃,h₄⟩
    constructor <;> linarith

variable {S : LongLine E L} {D : Submodule ℂ E}

/-- Every admissible distance of the centers gives the same difference. -/
theorem difference_scale (hd : Dense (D : Set E)) (hc : S.Common D) (ha : S.Heights D)
    (hr : L < 2*r) (hs : 0 < s) (hx : x ∈ D) :
    S.difference hr x = (r/(2*s)) • (energy (group (S (s-r) (2*r) hr)) x -
      energy (group (S (-s-r) (2*r) hr)) x) := by
  let K := UniqueCFT.Diamond.LongLine.operators hc
  have hl := UniqueCFT.Diamond.LongLine.cap_line hc ha
  have hp : 0 < r := by linarith [hl.base]
  have he : K (r/2-r) (2*r) - K (-r/2-r) (2*r) =
      (r/(2*s)) • (K (s-r) (2*r) - K (-s-r) (2*r)) := by
    apply separates_expectation hd
    intro ξ
    obtain ⟨b,q,hq⟩ := hl ξ
    have h₀ (u : ℝ) := hq.centered u r hr
    obtain ⟨_,_,hq₁,_⟩ := hq.diamond
    rw [map_sub, map_smul, map_sub, smul_eq_mul]
    rw [h₀, h₀, h₀, h₀, hq₁, hq₁, hq₁, hq₁]
    field_simp
    ring
  have hv := congrArg (fun A : symmetricPart D => A.val ⟨x,hx⟩) he
  change (K (r/2-r) (2*r)).val ⟨x,hx⟩ - (K (-r/2-r) (2*r)).val ⟨x,hx⟩ =
    (r/(2*s)) • ((K (s-r) (2*r)).val ⟨x,hx⟩ - (K (-s-r) (2*r)).val ⟨x,hx⟩) at hv
  simp only [K, UniqueCFT.Diamond.LongLine.operators_apply hc hr] at hv
  exact hv

theorem forward_open : IsOpen forward := by
  have h₁ : Continuous fun q : Point => ‖position q‖ := by fun_prop
  have h₂ : Continuous fun q : Point => time q := by fun_prop
  exact isOpen_lt h₁ h₂

theorem backward_open : IsOpen backward := by
  have h₁ : Continuous fun q : Point => ‖position q‖ := by fun_prop
  have h₂ : Continuous fun q : Point => -time q := by fun_prop
  exact isOpen_lt h₁ h₂

/-- Long double cones with one fixed tip exhaust an open cone. -/
theorem cone_core {O : Set Point} (hO : IsOpen O) {N : ℝ → Set Point}
    (h : ∀ q ∈ O, ∀ a, ‖position q‖ + |time q| < a → q ∈ N a) :
    CoreFor (eventual (fun a : ℝ => G.net.alg (N a)) atTop) (G.net.alg O) := by
  apply LocalLower.core (P := G.net) _ hO
  intro q hq
  let c := ‖position q‖ + |time q| + 1
  have hc : Continuous fun q : Point => ‖position q‖ + |time q| := by fun_prop
  refine ⟨O ∩ {w | ‖position w‖ + |time w| < c}, hO.inter (isOpen_lt hc continuous_const),
    ⟨hq, (lt_add_one _ : ‖position q‖ + |time q| < c)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop c] with a ha
  exact G.net.mono fun w hw => h w hw.1 a (hw.2.trans_le ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
