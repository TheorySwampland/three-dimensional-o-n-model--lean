module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Ground

/-! The physical origin for a common radial input. At width `a`, the
first lattice mirror lies at physical distance `8*a`. A single
resolution of the charged vector therefore starts three heat
doublings earlier than the lattice inspection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (lift inner_lift)
open NonGaussian (betaChi)
open Wall (Observable predict vacuum)
open Mixing (reflection)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace Topology

open Selection.Threshold (Fiber)
open Mixing (distance Resolution)
open Square (wall)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ} {a : κ → ℝ}
  {P : Fiber} {χ : P.Charge} {M : ℝ}

theorem scale_limit (hn : Tendsto N l atTop) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Tendsto (fun i => (distance (radius r (N i)) k : ℝ) / N i)
      l (𝓝 ((2:ℝ)^(k+3) * r)) := by
  have h := (tendsto_nat_ceil_mul_div_atTop (by positivity : 0 ≤ 2*r)).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  rw [show (2:ℝ)^(k+3)*r = ((2:ℝ)^k * 4) * (2*r) by rw [pow_add]; ring]
  refine (h.const_mul ((2:ℝ)^k * 4)).congr fun i => ?_
  · simp only [Function.comp_apply,distance,radius,size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

/-- Only lattice pairings of the original operators enter this input.
There is no choice of a pointwise kernel representative in these data. -/
structure Profile (P : Fiber) (χ : P.Charge) (l : Filter ι) (m : Filter κ)
    (N : ι → ℕ) (a : κ → ℝ) (T : Operators N a) (M : ℝ) where
  resolution : Resolution P
  charge : P.project χ (resolution.state 0) = resolution.state 0
  bound : ‖resolution.state 0‖ ≤ M
  operator : ∀ᶠ j in m, ∀ᶠ i in l, Preserves (T j i) ∧ ‖T j i‖ ≤ M
  thermal : ∀ᶠ j in m, ∀ k : ℕ, ∃ D : P.E →L[ℝ] P.E, ‖D‖ ≤ 1 ∧
    ∀ u : ι → ℕ, Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^(k+3) * a j)) →
      Tendsto (fun i => reflection (wall (T j i)) (wall (T j i)) (u i)) l
        (𝓝 (‖D (resolution.state (k+3))‖^2))

variable {T : Operators N a}

theorem Profile.input (h : Profile P χ l m N a T M) (hn : Tendsto N l atTop)
    (ha : ∀ᶠ j in m, 0 < a j) (hd : 0 ≤ P.bottom χ) :
    Input P χ l m N a T M := by
  refine ⟨h.operator,?_⟩
  filter_upwards [ha,h.thermal] with j hj ht
  let x := h.resolution.component h.charge
  refine ⟨offset x 3,(offset_norm x hd 3).trans h.bound,fun k => ?_⟩
  obtain ⟨D,hD,hlim⟩ := ht k
  exact ⟨D,hD,hlim _ (scale_limit hn hj k)⟩

theorem Profile.ground (h : Profile P χ l m N a T M)
    (hs : Mixing.SimpleBottom P χ) (hp : h.resolution.state 0 ∈ P.positive)
    (hx : h.resolution.state 0 ≠ 0) :
    ∃ c > (0 : ℝ), Tendsto (fun k => (((2:ℝ)^k)^(P.bottom χ)) • h.resolution.state k)
      atTop (𝓝 (c • P.ground χ)) := by
  let x := h.resolution.component h.charge
  obtain ⟨c,hc,he⟩ := chosen x hs hp h.charge hx
  exact ⟨c,hc,by rw [← he]; exact ground_limit x⟩

/-- A common pair of lattice kernels can be selected while preserving
the prescribed finite vector tests on both sides. -/
theorem Profile.pair {ψ : P.Charge} {V : Operators N a}
    (h : Profile P χ l m N a T M) (h' : Profile P ψ l m N a V M)
    (he : P.bottom ψ = P.bottom χ) (q : Fin 3) (ht : Current.BoundedTwist)
    (hd : 0 ≤ P.bottom χ) (hM : 0 ≤ M) (hn : Tendsto N l atTop)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ j in m, 0 < a j) (E F : Table N a) :
    ∃ (K J : Family N a) (U W : Operators N a) (Q : ℝ × κ × ι → Wall.Pair),
      (∀ᶠ j in m, ∀ᶠ i in l, Fits (K j i) (T j i) (U j i) (E j i) (N i) ∧
        Fits (J j i) (V j i) (W j i) (F j i) (N i)) ∧
      Represents l m a (P.bottom χ) (sample K) Q ∧
      Delete.Exterior.Represents l m
        (Delete.Exterior.translated q N a (P.bottom χ) (sample J)) (P.bottom χ) Q ∧
      Delete.Exterior.Near (Delete.Exterior.limits l m) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Delete.Exterior.Far (Delete.Exterior.limits l m) (fun z => N z.2.2) Q := by
  obtain ⟨K,U,hK,hU⟩ := (h.input hn hp hd).select hn hp E
  obtain ⟨J,W,hJ,hW⟩ := (h'.input hn hp (by rwa [he])).select hn hp F
  obtain ⟨Q,hQ⟩ := Positive.pair hK hJ he q ht hd hM hn ha hp
  refine ⟨K,J,U,W,Q,?_,hQ⟩
  filter_upwards [hU,hW] with j hu hw
  exact hu.and hw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
