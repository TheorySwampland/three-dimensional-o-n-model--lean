module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Cross

/-! The four translated terms give a secant limit at fixed physical step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Visible.Spin (Family)
open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate.Discrete (Raw)
open Shell (mirror mirror_nonneg)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {ν : Grid.Law}

theorem jump_limit (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    (hν : IsFreeBoundaryState betaChi ν) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {V : ℕ → Raw} {q : ℕ → ℕ} {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hd : ∀ᶠ i in atTop, CubicTensor (V i) ∧
      (∀ a b, IsBoundedObservable (fun σ => V i σ a b)) ∧
      (∀ a b, DependsOn (fun σ => V i σ a b) (box (q i) : Set Site)) ∧
      q i + ⌊h * n i⌋₊ ≤ ⌊ρ * n i⌋₊)
    (X : Family (Ambient Q))
    (hr : ∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ a b,
      Interior.turn s hw hO (X a b) = Parity.rotate O X a b)
    (j : Fin 3)
    (hc : ∀ a b {v : ℕ → Site} {x : Point 2},
      Tendsto (fun i => position (Response.mesh (n i)) (v i)) atTop (𝓝 x) →
      Tendsto (fun i => (n i:ℝ)^6 * cross ν (V i) j a b (v i)) atTop
        (𝓝 ⟪X a j,Interior.shift s x (X b j)⟫)) :
    Tendsto (fun i => (n i:ℝ)^3 * mirror ν (jump (V i) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊) atTop
      (𝓝 (Real.sqrt |⟪Interior.jump s X j h,
        Interior.plane s hw 2 ρ (Interior.jump s X j h)⟫|)) := by
  have hs : Tendsto (fun i => (n i:ℝ)^6 * mirror ν (jump (V i) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊ ^ 2)
      atTop (𝓝 ⟪Interior.jump s X j h,Interior.plane s hw 2 ρ (Interior.jump s X j h)⟫) := by
    rw [Interior.cross_plane s hw X hr ρ h j]
    have hz := wall_limit hn hρ
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ =>
        let ha := step_limit hn hh a
        let hb := add_limit hz (reflected_limit hn hh b)
        ((((hc a b (sub_limit hb ha)).sub (hc a b hb)).sub
          (hc a b (sub_limit hz ha))).add (hc a b hz)).const_mul (sign b * sign j)
    refine hs.congr' ?_
    filter_upwards [hd] with i hi
    obtain ⟨ht,hb,hl,hq⟩ := hi
    rw [long_sq hν ht hb hl hq j]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm ((n i:ℝ)^6) (sign b * sign j)]
    simp only [mul_add,mul_sub]
  refine hs.abs.sqrt.congr fun i => ?_
  have hm := mirror_nonneg ν (jump (V i) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊
  rw [show (6:ℕ) = 3*2 from rfl,pow_mul,← mul_pow,
    abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (mul_nonneg (by positivity) hm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
