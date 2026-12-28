module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The annular source is a fixed two-leg experiment read
at smaller radii, with one inverse power for its scalar energy.
The dilation acts on the original magnetic smearing functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable (X : Pulse) (hQ : HasProducts Q) (Δ d : ℝ) (s : Spacing)

def leg (g : RealTest) : RealTest :=
  s.val ^ (Δ-3) • Dilation.probe (reciprocalScale s) g

def scale : Pulse where
  pair := (leg Δ s X.pair.1,leg Δ s X.pair.2)
  center := X.center
  gain := s.val^(-d) * X.gain

theorem leg_component (g : RealTest) (i : Fin (2:ℕ+)) :
    componentTest i (leg Δ s g) =
      s.val ^ (Δ-3) • Dilation.pull (reciprocalScale s) (componentTest i g) := by
  apply SchwartzMap.ext
  intro x
  change (s.val^(Δ-3) • g (s.val⁻¹ • x)) • EuclideanSpace.single i (1:ℝ) =
    s.val^(Δ-3) • (g (s.val⁻¹ • x) • EuclideanSpace.single i (1:ℝ))
  rw [smul_assoc]

theorem leg_magnetic (g : RealTest) (ω : Field 2) :
    magnetic ω (leg Δ s g) = magnetic (field Δ s ω) g := by
  simp only [magnetic,leg_component,map_smul]
  rfl

theorem scale_pair (ω : Field 2) :
    (X.scale Δ d s).pair.read ω = X.pair.read (field Δ s ω) := by
  simp only [scale,Infrared.Dipole.read,leg_magnetic]

theorem value_ae :
    (X.value hQ : Field 2 → ℝ) =ᵐ[Q.toMeasure]
      (fun ω => X.gain * (X.pair.read ω - X.center)) := by
  filter_upwards [Lp.coeFn_smul X.gain (dipole X.pair hQ - probe Q X.constant),
    Lp.coeFn_sub (dipole X.pair hQ) (probe Q X.constant),
    (dipole_memLp X.pair hQ).coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ X.constant] with ω he hs hp hc
  rw [value,he,Pi.smul_apply,hs,Pi.sub_apply,dipole,hp,probe,hc]
  rfl

theorem scale_value (hs : Scales Q Δ) :
    (X.scale Δ d s).value hQ = s.val^(-d) • action hs s (X.value hQ) := by
  apply Lp.ext
  refine ((X.scale Δ d s).value_ae hQ).trans ?_
  filter_upwards [Lp.coeFn_smul (s.val^(-d)) (action hs s (X.value hQ)),
    Lp.coeFn_compMeasurePreserving (X.value hQ) (preserves hs s),
    (preserves hs s).quasiMeasurePreserving.ae_eq_comp (X.value_ae hQ)]
      with ω hc he hv
  erw [hc,Pi.smul_apply,action,he,hv,X.scale_pair]
  change s.val^(-d) * X.gain * _ = s.val^(-d) * (X.gain * _)
  exact mul_assoc _ _ _

theorem scale_support (hx : X.supported a) : (X.scale Δ d s).supported (s.val*a) := by
  intro x h
  have hh : radius (s.val⁻¹ • x) ∉ Set.Ioo (a/4) (a/2) := by
    intro hy
    have he : radius (s.val⁻¹ • x) = s.val⁻¹ * radius x :=
      Stress.Geometry.radius_smul (inv_pos.mpr s.property).le x
    rw [Set.mem_Ioo,he,← div_eq_inv_mul,lt_div_iff₀ s.property,div_lt_iff₀ s.property] at hy
    exact h ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  change s.val^(Δ-3) * X.pair.1 (s.val⁻¹ • x) = 0 ∧
    s.val^(Δ-3) * X.pair.2 (s.val⁻¹ • x) = 0
  simp only [(hx _ hh).1,(hx _ hh).2,mul_zero,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse
end
