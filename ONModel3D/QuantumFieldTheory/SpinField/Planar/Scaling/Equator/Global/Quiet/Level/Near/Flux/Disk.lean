module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Chart
import UniqueCFT.Entropy.WordMotion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the flux estimate on the physical hemisphere disk.
All dependence on the cap latitude enters through its strength
and the strict bound on its cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Planar.Recovery.Plane (future past space halfSpace recordSpace)
open Sphere (free)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open QFTInfra.Foundation (Point)
open scoped Topology

def odd (Δ T s : ℝ) := 2*T*(2*slope (3-Δ)*s)
def even (Δ T s : ℝ) := 2*T*(8*curve (3-Δ)*s^2)

def error (Δ T s p q r L t : ℝ) :=
  Flux.expenses Δ T (4*s) (odd Δ T s) (even Δ T s) p q r L t

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H} {G : Ground H}
    {Δ T s r L t c : ℝ} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    {hf : Stress.ConformalLaw Q Δ} {h₀ : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹
local notation "ht₀" => tilt_preserving hν hS hp hQ

include ha hl hn in
theorem bound
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = G.vacuum) (hΩ' : ‖G.vacuum‖ ≤ 1)
    (hangle : AngleReach J (standard G.base.1 G.base.2) ht₀)
    (hact : Fan.Acts (G.net.cut 0) J hm c₀)
    (hcover : Disk.Covers hd hf h₀ G J)
    (hM : Approximable (planeNet G.net (Metric.ball 0 2)))
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : 1 ≤ T)
    (hs : 0 < s) (hs' : s ≤ 1/4) (hc : |c| < 1)
    (hR : Flux.Ready Δ T (4*s) (odd Δ T s) (even Δ T s) r L t) :
    let W := fun b => source (3-Δ) T (rim (3-Δ) b s)
    |Near.cost u₀ G J (W c) + Near.cost u₀ G J (W (-c)) -
      2*(T * deriv (free u₀) T - free u₀ T)| ≤
      error Δ T s (Band.pressure u₀ T) (Band.pressure u₀ (2*T)) r L t := by
  intro W
  have hT' := zero_lt_one.trans_le hT
  have hΔ' := prepare_dimension hν hS hp hQ hd
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hM' : Approximable (G.net.cut 0) := by
    obtain ⟨u,_,he,_⟩ := hcover.inverse two_pos
    rw [← he]
    obtain ⟨S,hS⟩ := hM
    exact ⟨_,hS.conjugate u⟩
  have hk : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have hB : 1 ≤ (1-|c|)^(-(3-Δ))*T :=
    one_le_mul_of_one_le_of_one_le
      (one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hc) (sub_le_self _ (abs_nonneg _))
        (neg_nonpos.mpr hk)) hT
  have hF := (edge_bound hk hc (le_refl |c|) s).upper hT'.le le_rfl hc
  have hc' := (abs_neg c).le
  have hG := (edge_bound hk hc hc' s).upper hT'.le le_rfl hc
  obtain ⟨X,hX⟩ := hF.reads u₀ hh.1
  obtain ⟨Y,hY⟩ := hG.reads u₀ hh.1
  have he := hX.exp_mem hΔ' hh.2.2 hF (zero_lt_one.trans_le hB)
  have he' := hY.exp_mem hΔ' hh.2.2 hG (zero_lt_one.trans_le hB)
  have hw := located hΔ' hT'.le hs hs' hc hF hX
  have hw' := located hΔ' hT'.le hs hs' (hc'.trans_lt hc) hG hY
  have hw'' := located_pair hΔ' hT'.le hs hs' hc hF hG hX hY
  have hh' : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ :=
    Planar.Recovery.Layer.Match.Sphere.conformal_map hf _
  unfold W
  rw [cost_edge u₀ hcover hh.2.2 hΔ' hT' hc le_rfl hX he,
    cost_edge u₀ hcover hh.2.2 hΔ' hT' hc hc' hY he']
  exact Flux.result hν hS ha hl hn hp hQ hd hh' hΩ hΩ' hangle hact hM' hΔ hT'
    (by positivity) hR hF hG hB hX hY he he' hw hw' hw''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim
end
