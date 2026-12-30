module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Obtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! The estimate in one block for all rows below a fixed fraction of the
correlation length. The information of two shells and the residual
comparison enter as separate conditions, uniform in the rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block
open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

/-- The averaged information of the two shells is small for all rows.
A small bound at one large block multiplier is enough. -/
def ShellAverage : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℝ in atTop, ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (β : ℝ) (ν : Grid.Law), Row β ν → (B:ℝ) * Thermal.m β ≤ θ →
        Band.Offered β ν n M δ m B (ENNReal.ofReal ε)

/-- The residual comparison in one block at one length. -/
def ResidualAt (β : ℝ) (ν : Grid.Law) (k : ℕ) (W : Grid.Window) (D m ε ℓ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), N.length b = ℓ →
    let L := ⌊m * ℓ⌋₊
    ∀ (j : I → Nets.Label) (A : Finset I) (c v : Site), Panel N r ω b j A c L v →
      ∀ w ∈ Root.cell, ∀ J ∈ pinsets v, ∀ a : Coefficient,
        (∀ i, a i ∈ Set.Icc 0 (1 + Height.amplitude)) →
        let x : Profile := fun i => Height.Minimum.observe a (Mesh.Height.point N.k N.D i - w)
        keptInfo β N W ν r ω b j A c L v J x ≤ ENNReal.ofReal ε +
          innerInfo β N ν r ω b j A c L v J x + outerInfo β N ν r ω b j A c L v J x

def Residual (k : ℕ) (W : Grid.Window) (D m ε θ : ℝ) : Prop :=
  ∀ᶠ ℓ : ℝ in atTop, ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ℓ * Thermal.m β ≤ θ →
    ResidualAt β ν k W D m ε ℓ

def ResidualFamily : Prop :=
  ∀ m D ε : ℝ, 100 ≤ m → 0 < D → D ≤ m → 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ), ∃ θ : ℝ, 0 < θ ∧
      Residual k (Grid.Window.standard k hk) D m ε θ

variable {β η c C : ℝ} {ν : Grid.Law}

theorem regular (hν : Row β ν) (hc : 0 < c) (hg : Reheat.Growth η c C) (R : ℕ)
    (hR : (R:ℝ) * Thermal.m β ≤ 1) : Charge.Regular (boxSum ν) (3/2+η) c⁻¹ R := by
  intro r hr hrR
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0:ℝ) < R := hr'.trans_le (Nat.cast_le.mpr hrR)
  have he := hg β hν.band r R hr hrR hR
  rw [← hν.state] at he
  rw [← inv_div,Real.inv_rpow (by positivity),← mul_inv,le_inv_mul_iff₀ (by positivity)]
  exact he.1

/-- The block multiplier is chosen after the shell count, and the small
information budget before both. -/
theorem parameters {M ξ : ℝ} {δ : ℕ → ℝ} (hA : ShellAverage) (hM : 1 ≤ M) (hδ : ∀ n, 0 < δ n)
    (R : ℕ → ℕ) (D : ℕ → ℝ) (hξ : 0 < ξ) :
    ∃ (n : ℕ) (m ε θ : ℝ), 100 ≤ m ∧ D n ≤ m ∧ 0 < ε ∧ 0 < θ ∧
      price (R n) ^ (n+n) * (6 * ENNReal.ofReal ε) ≤ ENNReal.ofReal (ξ^2) ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
        (width ⌊m*ℓ⌋₊ : ℝ) * Thermal.m β ≤ θ →
        Band.Offered β ν n M (δ n) m (width ⌊m*ℓ⌋₊) (ENNReal.ofReal ε) := by
  obtain ⟨n,_,he⟩ := hA
  let P := max 1 ((price (R n) ^ (n+n)).toReal * 6 * 1 / ξ^2)
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨m,hm,hD,θ,hθ,hB⟩ := ((eventually_ge_atTop (100:ℝ)).and
    ((eventually_ge_atTop (D n)).and (he M hM (δ n) (hδ n) (1/P) (by positivity)))).exists
  refine ⟨n,m,1/P,θ,hm,hD,by positivity,hθ,
    Stress.Fixed.Construction.Mesh.Root.Block.Band.cost_le _ _ hξ hP (le_max_right _ _),?_⟩
  exact (Stress.Fixed.Construction.Mesh.Root.Block.Band.width_tendsto (by linarith)).eventually hB

open Stress.Fixed.Construction.Mesh.Root.Block.Band in
theorem localEstimate (hη : 0 < η) (hc : 0 < c) (hg : Reheat.Growth η c C)
    (hA : ShellAverage) (hr : ResidualFamily) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ), ∃ θ : ℝ, 0 < θ ∧
        LocalEstimate k (Grid.Window.standard k hk) D m ξ θ := by
  let limit (n : ℕ) := max (100 / margin n) (max (2 * (2 / (c⁻¹)⁻¹)^2) (9 * slidingConstant))
  obtain ⟨n,m,ε,θ,hm,hu,hε,hθ,hp,ho⟩ :=
    parameters hA maxWeight_ge margin_pos costRadius limit hξ
  obtain ⟨hn,hv⟩ := max_le_iff.mp hu
  obtain ⟨hl,hh⟩ := max_le_iff.mp hv
  have hm' : 0 < m := by linarith
  have hd := spacing_pos n hm'
  have hdm := spacing_le n hm'
  refine ⟨m,spacing n m,hm,hd,hdm,?_⟩
  filter_upwards [hr m (spacing n m) ε hm hd hdm hε] with k ht hk
  obtain ⟨τ,hτ,ht⟩ := ht hk
  refine ⟨min τ (min θ 1 / (3*m)),lt_min hτ (div_pos (lt_min hθ one_pos) (by positivity)),?_⟩
  filter_upwards [ht,ho,eventually_ge_atTop 4] with ℓ hℓ hB hℓ' β ν hν hmass
  have hm₀ := m_nonneg (Length.in_band hν.band)
  have hw : (width ⌊m*ℓ⌋₊ : ℝ) * Thermal.m β ≤ min θ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).mp (hmass.trans (min_le_right _ _))
    have h₂ := mul_le_mul_of_nonneg_right (block_bounds hm hℓ').2 hm₀
    linarith only [h₁,h₂]
  intro I _ N hNk hND r ω b hb
  have hr' := hℓ β ν hν (hmass.trans (min_le_left _ _)) (I := I) N hNk hND r ω b hb
  have hB' := hB β ν hν (hw.trans (min_le_left _ _))
  subst ℓ
  intro L j A y v hP w hw' J hJ
  have hs := space_of_spacing hP.comparable b hm hn hND
  obtain ⟨hlo,hup⟩ := Detect.Mesh.Root.Block.Band.actual_dose_regular hν hη (inv_pos.mpr hc)
    (regular hν hc hg) hm hl hh N b (hw.trans (min_le_right _ _))
  have he := Detect.Mesh.Root.Block.Band.obtains hν N (Grid.Window.standard k hk) r ω b j A y L v w J n m ε
    hP hJ (block_large hm (N.length_four b)) (by linarith) rfl hs.positive
    hs.lengths hs.large hs.small hlo hup hB' (hr' j A y v hP w hw' J hJ)
  rw [hND,radius_eq n hm'] at he
  exact Height.Distance.mean_le hξ.le (he.trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
