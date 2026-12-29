module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Charge

/-! Transfer the two full-state wall estimates to the same calibrated
magnetic row, uniformly in the number of restarts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Stress (ConformalLaw)

/-- The relative charge of a bounded marker is measured at the
same radius as its improved reflected estimate. -/
def Radial (μ : FieldLaw 2) (Δ α r lo hi A B : ℝ) (X U : Row) : Prop :=
  ∀ s : Spacing, s.val ≤ r →
    Dual μ Δ s X (A * s.val^(2*Δ)) ∧
    ∃ b ∈ Set.Icc lo hi, Dual μ Δ s (remainder X U b) (B * s.val^(2*Δ + 2*α))

def Near (ν : State) (D : ℕ → ℕ) (l : Filter ℕ) (ψ : RealTest)
    (e freq δ : ℝ) (F : ℕ → Fin 2 → Ω → ℝ) : Prop :=
  ∀ᶠ k in l, (∫ σ, |F k 0 σ - e * Real.sin (freq * reference ν ψ (D k) σ)|
    ∂ν.toMeasure) ≤ δ

def Dilation (ν : State) (D : ℕ → ℕ) (l : Filter ℕ) (Δ : ℝ) : Prop :=
  ∀ m : ℕ, ∀ᶠ k in l, |Stair.multiplier ν m (D k) ((width m:ℝ)^Δ)| ≤ 2

/-- The order of quantifiers keeps the resulting coefficients and
radii independent of the restart depth and of the terminal alphabet. -/
def Family {ν : State} (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (μ : FieldLaw 2) (ψ : RealTest) (Δ α e freq δ r lo hi A B : ℝ) : Prop :=
  ∀ {l : Filter ℕ} [l.NeBot] {D : ℕ → ℕ} {F : ℕ → Fin 2 → Ω → ℝ} {X : Row},
    Tendsto D l atTop → Dilation ν D l Δ →
    HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) μ →
    (∀ k, VectorTest (box (D k)) (F k)) →
    (∀ k σ, |F k 0 σ| ≤ 1) →
    Near ν D l ψ e freq δ F →
    Restart.Approx ν S l D (fun k => F k 0) X.apply →
    X.bounded →
    Radial μ Δ α r lo hi A B X (magnetic ψ)

variable {ν : State} {S : LatticeFamily} {μ : FieldLaw 2} {ψ : RealTest}
    {α C K A B Δ e : ℝ}

theorem radial (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hc : ConformalLaw μ Δ) (hΔ : 0 ≤ Δ) (hψ : Pack.Probe μ ψ)
    (hU : (magnetic ψ).square μ) (he : 0 < e) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ δ R lo hi A' B' : ℝ, 0 < δ ∧ 0 < R ∧ R ≤ 1 ∧ 0 < lo ∧ lo ≤ hi ∧
      0 ≤ A' ∧ 0 ≤ B' ∧ Family g.free S μ ψ Δ α e freq δ R lo hi A' B' := by
  obtain ⟨a,V,ha,hp⟩ := Stair.profiles g hψ.positive hψ.nonneg
  obtain ⟨f₀,h₀,hc'⟩ := calibrated g (zero_lt_one.trans_le r.constant) ha V he
  refine ⟨f₀,h₀,fun f hf hf' => ?_⟩
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hcal⟩ := hc' f hf hf'
  obtain ⟨P,hP,hw⟩ := origin_wall r g ht
  obtain ⟨R,hR,hR',hwall⟩ := radius (threshold C K)
  let A' := near C K P * costFactor C Δ 0
  let B' := far C V hi P * costFactor C Δ α
  have hC := g.constant_pos
  have ha' : 0 ≤ A' := mul_nonneg (by unfold near; positivity) (costFactor_nonneg ..)
  have hb' : 0 ≤ B' := mul_nonneg (by unfold far; positivity) (costFactor_nonneg ..)
  refine ⟨δ,R,lo,hi,Real.sqrt A',Real.sqrt B',hδ,hR,hR',hlo,hhi,
    Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_⟩
  intro l _ D F X hd hz hl hF hB hnear happ hX s hs
  obtain ⟨m,hm,hs₁,hs₂⟩ := hwall s hs
  let u := width m
  let c (k) := ratio betaChi (box (u*D k)) (F k)
    (Match.magnetic (box (D k)) (Stair.window ν (D k) ψ))
  have hraw : ∀ᶠ k in l, c k ∈ Set.Icc lo hi ∧
      (∫ σ, wall betaChi (box (u*D k)) (F k 0) σ ^ 2 ∂ν.toMeasure) ≤
        (Real.sqrt A' * s.val^(2*Δ))^2 ∧
      (∫ σ, wall betaChi (box (u*D k))
        (fun τ => F k 0 τ - c k * reference ν ψ (D k) τ) σ ^ 2 ∂ν.toMeasure) ≤
        (Real.sqrt B' * s.val^(2*Δ + 2*α))^2 := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1),hz m,hnear] with k hk hm' hn
    have hu := Nat.le_mul_of_pos_left (D k) (width_pos m)
    have hw' := (hp (D k) hk).2
    obtain ⟨hu',hi'⟩ := hcal hk hu (wide hk hm).2 (r.magnetic 0 _ _ hk hu)
      hw' hw' (hF k) (hB k) hn
    refine ⟨hi',?_⟩
    have hc₁ : |c k| ≤ hi := (abs_of_pos (hlo.trans_le hi'.1)).trans_le hi'.2
    rw [mul_pow,mul_pow,Real.sq_sqrt ha',Real.sq_sqrt hb']
    exact charges g hk hΔ hm' hs₂ hP (hw _ _ hk hm) hw' (hF k) (hB k) hu' hc₁
  have η := marker g.free hS hl.1 happ
  have hx := hX.square μ
  have hv : 0 < s.val := s.property
  refine ⟨transfer g.free hS hl.1 hc hx η (fun k => (hF k).continuous 0)
    (hs.trans hR') hs₁ (by positivity) (hraw.mono fun _ h => h.2.1),?_⟩
  exact transfer_sub g.free hS hl.1 hc hx hU η
    (reference_paired g.free hS hl hψ.interior) (fun k => (hF k).continuous 0)
    (fun _ => (VectorTest.magnetic _ _).continuous 0) (hs.trans hR') hs₁
    (by positivity) (hraw.mono fun _ h => h.1) (hraw.mono fun _ h => h.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
