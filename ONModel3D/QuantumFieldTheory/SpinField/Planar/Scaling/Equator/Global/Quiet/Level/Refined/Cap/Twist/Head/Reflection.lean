module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Transfer

/-! A disk reflection preserves the rate of every operator preparation and the convergence of the prepared unit vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Cap.Belt (Paid gaps)

open Passage (Stream)
variable {Y : ℕ → H} {J : Conjugation H}

theorem reflected (hf : J.act Ω = Ω) (h : Prepares B Ω x C) :
    Prepares (J.image B) Ω (J.act x) C := by
  intro n hn
  obtain ⟨Z,hZ,hm,he⟩ := h n hn
  refine ⟨J.push Z,?_,(J.push_norm_le _).trans hm,?_⟩
  · rw [← J.image_commutant]
    exact J.push_mem_image hZ
  rwa [J.push_apply,hf,← map_sub,J.act.norm_map]

theorem stream (hf : J.act Ω = Ω) (h : Stream B Ω Y x C) :
    Stream (J.image B) Ω (fun n => J.act (Y n)) (J.act x) C :=
  ⟨(J.act.norm_map _).trans h.unit,fun n => (J.act.norm_map _).trans (h.units n),
    h.positive,(J.act.continuous.tendsto _).comp h.limit,reflected hf h.original,
    fun n => reflected hf (h.prepares n)⟩

variable [TopologicalSpace.SeparableSpace H]

theorem reflected_limit (hm : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (p : ℂ) (hb : 0 < b) (he : b < r)
    (hv : Stream (M₀ (ball p b)).commutant G.vacuum Y x C) :
    Tendsto (fun n => mutualInfo (Y n) (M₀ (ball p r)).commutant (M₀ (ball p b)))
      atTop (𝓝 (mutualInfo x (M₀ (ball p r)).commutant (M₀ (ball p b)))) := by
  obtain ⟨K,hK,h⟩ := Rail.inverse hm hc p
  have hk := stream hK hv
  rw [K.image_commutant,h b hb,VonNeumannAlgebra.commutant_commutant] at hk
  have hu := one_div_lt_one_div_of_lt hb he
  have ht := Passage.disk hm hc hr p (one_div_pos.mpr (hb.trans he)) hu hk
  have hh := (ht.swap hk.unit hk.units
    (anti (hm.planar.isotone (ball_subset_ball hu.le)))).limit
  have eq (z : H) (hz : ‖z‖ = 1) :
      mutualInfo (K.act z) (M₀ (ball p (1/r))) (M₀ (ball p (1/b))).commutant =
        mutualInfo z (M₀ (ball p r)).commutant (M₀ (ball p b)) := by
    have hw := K.mutual_eq hz (M₀ (ball p r)).commutant (M₀ (ball p b))
    rwa [K.image_commutant,h r (hb.trans he),h b hb,
      VonNeumannAlgebra.commutant_commutant] at hw
  rw [eq _ hv.unit] at hh
  exact hh.congr fun n => eq _ (hv.units n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
