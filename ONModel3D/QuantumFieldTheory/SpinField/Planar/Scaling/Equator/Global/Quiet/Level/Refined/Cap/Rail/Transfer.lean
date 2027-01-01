module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Disk
public import UniqueCFT.Entropy.Pulse.Antiunitary
import Mathlib.Tactic.Positivity

/-! Conjugation transports both the finite information condition
and the norm of a normalized preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {p c : ℂ} {r b d s : ℝ}

local notation "M₀" => planeNet G.net

open MeasureTheory Filter

theorem Budget.reflect (J : Conjugation H) (hf : J.act Ω = Ω)
    (h : Budget (J.image L) Ω (J.image X) (J.image P)) : Budget L Ω X P := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,fun s hs Y hy hn hx hi => ?_⟩
  have hg : J.push Y ∈ (J.image L).commutant := by
    rw [← J.image_commutant]
    exact J.push_mem_image hy
  have he : J.push Y Ω = J.act (Y Ω) := by rw [J.push_apply,hf]
  have hz : ‖J.push Y Ω‖ = 1 := by rw [he,J.act.norm_map,hx]
  have hm : FiniteInfo (J.push Y Ω) (J.image X) (J.image P) := by
    rw [he]
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact congrArg (fun z => z - 1/(1+t)) (J.resolvent_eq hx X P ht).symm
  have hk := hh s hs _ hg ((J.push_norm_le _).trans hn) hz hm
  rwa [he,J.mutual_eq hx] at hk

variable [TopologicalSpace.SeparableSpace H]

theorem reverse (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (p : ℂ) (hb : 0 < b) (he : b < r) :
    Budget (M₀ (ball p b)).commutant G.vacuum (M₀ (ball p b)) (M₀ (ball p r)).commutant := by
  obtain ⟨J,hJ,h⟩ := inverse m hc p
  apply Budget.reflect J hJ
  rw [J.image_commutant,J.image_commutant,h b hb,h r (hb.trans he),
    VonNeumannAlgebra.commutant_commutant,VonNeumannAlgebra.commutant_commutant]
  exact disk m hc hr p (one_div_pos.mpr (hb.trans he)) (one_div_lt_one_div_of_lt hb he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
