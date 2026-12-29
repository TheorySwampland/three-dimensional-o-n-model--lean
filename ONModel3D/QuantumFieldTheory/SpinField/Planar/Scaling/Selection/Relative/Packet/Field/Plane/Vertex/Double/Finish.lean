module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.MomentBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Layers.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite lattice return bound, uniformly in bin number,
implies the required saving for the actual fixed-letter potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest axisTime axisTime_zero radius_axisTime)
open Annulus.Symmetry (fixedEigen)
open Recovery (Cut)
open Recovery.Strong.Magnetic (info)
open NonGaussian (betaChi)
open Reference Meet.Reading
open LocalTest (regular)
open scoped Topology ENNReal RealInnerProductSpace

def layerAperture (a : ℝ) (ha : 0 < a) (n : ℕ) : Spacing :=
  ⟨a/(4*(1+(n:ℝ)))^2,div_pos ha (sq_pos_of_pos (by positivity))⟩

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    (v : Model Q Δ m A) (h : Joint Q) {z : space Q Δ} {F : regular v.fixed}
    {ν : Collision.State} {S : LatticeFamily} {probe : RealTest}
    {w : Spacing → Spacing} {a : ℕ → Spacing}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "mirror0" => Collision.Mirror.point 0

theorem saving_of_finite_return (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : probe ≠ 0) (hQ : Q ∈ clusterLaws ν S probe) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S w (a n)) atTop (𝓝 (normalizedLaw Q)))
    (hn : ρ ≠ Measure.dirac (0 : Field 2))
    (hz : z ∈ fixedEigen v.system v.orthogonal 3) (hl : Lowest z)
    (hF : F ∈ v.U.Sym v.fixed)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (k : ℕ)
    (hR : ∀ (n : ℕ) (u : Point 2), u 0 = 0 → radius u ≤ 1 → ∃ c : ℕ → Cut,
      let b := layerAperture (1/2-v.a) (sub_pos.mpr v.actual.narrow) n
      Recovery.Block.Generates (stripBelow b.val (1/2-v.a)⁻¹) (normalizedLaw Q) c ∧
        ∀ j (r : Spacing), r.val ≤ b.val → finiteHoleBound ν S w a c j u r
          (C*((n:ℝ)+1)^k) b.val ε) :
    Saving h v z F := by
  obtain ⟨κ,δ,q,p,P,hp',hP,hpq,hq,hκ,hκ',hκq,hη,hδ,hδ',hδκ⟩ := return_parameters hε
  let d := 1/2-v.a
  have hd : 0 < d := sub_pos.mpr v.actual.narrow
  let b₀ : Spacing := ⟨d/16,div_pos hd (by norm_num)⟩
  have hb₀ : b₀.val ≤ 1 := by
    change (1/2-v.a)/16 ≤ 1
    linarith only [v.actual.room]
  obtain ⟨B,hB,hgrowth⟩ := heightConstant_growth v.system h z p k b₀ hb₀ hκ' hδ hδ' hC hq
  apply saving_of_centered_layers v h hF hη hB (k := 2*k+8) hP
  intro t ht L n y
  let x := spot t 0 y+midshift
  have hxt : x 0 = (t:ℝ) := centered_spot_height t y
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := zero_lt_one.trans_le ht₁
  have hx : 0 < x 0 := by rw [hxt]; exact ht₀
  have hx₀ : x ≠ 0 := fun he => hx.ne' (by rw [he,Pi.zero_apply])
  have hqr : unit.val ≤ x 0 := by rw [hxt]; exact ht₁
  let b := layerAperture d hd n
  have hb : b.val = b₀.val/((n:ℝ)+1)^2 := by
    change d/(4*(1+(n:ℝ)))^2 = (d/16)/((n:ℝ)+1)^2
    rw [add_comm (1:ℝ),mul_pow,div_div]
    norm_num
  have hb' : b.val ≤ 1 := by
    rw [hb]
    exact (div_le_self b₀.property.le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))).trans hb₀
  let D := stripBelow d (4*(1+(n:ℝ)))
  let E := stripBelow b.val d⁻¹
  obtain ⟨c,hc⟩ := Recovery.Block.generates D (normalizedLaw Q)
  have hD₀ : D ⊆ offPole := (stripBelow_lower hd).trans lower_offPole
  have hD₁ : mirror0 '' D ⊆ offPole := (stripAbove_upper hd).trans upper_offPole
  have hE₀ : E ⊆ offPole := (stripBelow_lower b.property).trans lower_offPole
  have hE₁ : mirror0 '' E ⊆ offPole := (stripAbove_upper b.property).trans upper_offPole
  have hI : inversion '' D ⊆ E := inversion_stripBelow (R := 4*(1+(n:ℝ))) hd
  have hI' : inversion '' (mirror0 '' D) ⊆ mirror0 '' E := inversion_stripAbove (R := 4*(1+(n:ℝ))) hd
  let τ := invertedHeight x hx
  let u := inversion x - τ.val • axisTime
  have he0 : axisTime 0 = 1 := axisTime_zero
  have hu0 : u 0 = 0 := by
    change (inversion x) 0 - τ.val * axisTime 0 = 0
    rw [he0,mul_one]
    exact sub_self _
  have hSquare : (t:ℝ)^2+‖y‖^2 ≤ radius x^2 := centered_spot_radius_sq t y
  have hrx : 1 ≤ radius x :=
    (sq_le_sq₀ zero_le_one (Geometry.radius_pos hx₀).le).mp
      (by simpa only [one_pow] using
        (one_le_pow₀ ht₁).trans ((le_add_of_nonneg_right (sq_nonneg ‖y‖)).trans hSquare))
  have hu₁ : radius u ≤ 1 := by
    refine (radius_remove_normal (inversion x)).trans ?_
    rw [inversion_norm hx₀]
    exact inv_le_one_of_one_le₀ hrx
  obtain ⟨c',hc',hreturn⟩ := hR n u hu0 hu₁
  have hClosed : ∀ r : Spacing, r.val ≤ b.val → E ⊆ remote u (quarterAperture r) := by
    intro r hr e he
    have hn : e 0 ≤ -b.val := he.1
    have hnorm := normal_le_radius (e-u)
    rw [Pi.sub_apply,hu0,sub_zero] at hnorm
    change r.val/4 < radius (e-u)
    linarith only [hn,hnorm,hr,neg_le_abs (e 0),show 0 < r.val from r.property]
  have hclose : τ.val • axisTime+u = inversion x := by
    dsimp only [u]
    abel
  have hscale (X : Radial.Ambient Q) (hX : AEStronglyMeasurable[info E ⊔ info (mirror0 '' E)] X ρ)
      (hXb : ∀ᵐ ω ∂ρ, |X ω| ≤ 1) :
      |⟪insertion v.system h z (inversion x) (halfHeight τ),zeroForecast Q X⟫| ≤
        heightConstant v.system h z p b κ δ (C*((n:ℝ)+1)^k) q * τ.val^(-1+κ) := by
    rw [← hclose]
    exact bounded_height_of_finite v.system h v.orthogonal hν hS hp hQ ha hlim hn hz hl
      hu0 he0 radius_axisTime hb' hp' hpq hq hκ hκ' hκq hδ hδ' hδκ (by positivity)
      hc' (stripBelow_lower b.property) hClosed hreturn X hX hXb τ
  obtain ⟨hWp,_⟩ := centeredLayer_moment v F L n P (by omega)
  have hLayer := inversion_forecast_moment v.system h v.orthogonal hz hl
    (zero_markov v.system hν hS hp hQ) hx hqr (zeroMirror_preserving v.system hν hS hQ)
    hc hD₀ hD₁ hE₀ hE₁ hI hI' hscale (centeredLayer v F L n)
    (centeredLayer_readable v F L n) hP hWp
  let η := κ-2*(2+κ)/(P:ℝ)
  have hRpow : (radius x^2)^(-2-η) ≤ ((t:ℝ)^2+‖y‖^2)^(-2-η) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hSquare (by linarith only [show 0 < η from hη])
  change |⟪insertion v.system h z x unit,zeroForecast Q (centeredLayer v F L n)⟫| ≤ _
  rw [hxt] at hLayer
  refine hLayer.trans ?_
  have hA := hgrowth n b hb
  have hNon : 0 ≤ B*((n:ℝ)+1)^(2*k+8) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hA lpNorm_nonneg)
    (mul_le_mul_of_nonneg_left hRpow (by positivity)) (by positivity)
    (mul_nonneg hNon lpNorm_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
