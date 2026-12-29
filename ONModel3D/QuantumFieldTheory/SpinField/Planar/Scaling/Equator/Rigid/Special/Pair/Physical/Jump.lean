module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Position

/-! A translated four-term covariance reads a macroscopic finite difference in the original field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate.Discrete (Raw)
open Shell (mirror mirror_nonneg)
open scoped Topology

def increment (Q : FieldLaw 2) (W : Grid.Window) (H : Grid.Marks)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (M : ℝ) (a : Spacing) (ρ : ℝ) (j : Fin 3) (h : ℝ) : ℝ :=
  let z : Point 2 := Pi.single 2 (2*ρ)
  let G (i l : Fin 3) (x : Point 2) :=
    ordinary Q (localWindow W Q a.val) H k hk M a 0 x i j l j
  Real.sqrt |∑ i, ∑ l, sign l * sign j *
    (G i l (z + sign l • (h • Critical.Rotation.axis l) - h • Critical.Rotation.axis i) -
      G i l (z + sign l • (h • Critical.Rotation.axis l)) -
      G i l (z - h • Critical.Rotation.axis i) + G i l z)|

variable {ν : Grid.Law} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {n : ℕ → ℕ} {a : Spacing} {M : ℝ}

theorem jump_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (Response.mesh (n i))) atTop (𝓝 Q))
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hd : ∀ᶠ i in atTop,
      let R := Grid.Net.reading W ν H k ((n i:ℝ)*a.val) M
      let q := Grid.Net.reach ((n i:ℝ)*a.val) M
      CubicTensor R ∧
      (∀ x y, IsBoundedObservable (fun σ => R σ x y)) ∧
      (∀ x y, DependsOn (fun σ => R σ x y) (box q : Set Site)) ∧
      q + ⌊h * n i⌋₊ ≤ ⌊ρ * n i⌋₊)
    (j : Fin 3) :
    let R := fun N : ℕ => Grid.Net.reading W ν H k ((N:ℝ)*a.val) M
    Tendsto (fun i => (n i:ℝ)^3 * mirror ν (jump (R (n i)) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊) atTop
      (𝓝 (increment Q W H k hk M a ρ j h)) := by
  intro R
  have hc (i l : Fin 3) {v : ℕ → Site} {x : Point 2}
      (hv : Tendsto (fun u => position (Response.mesh (n u)) (v u)) atTop (𝓝 x)) :=
    cross_limit hν hS hp hn hl W H k hk hg hM j i l (a := a) hv
  have hz := wall_limit hn hρ
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ =>
      let ha := step_limit hn hh a
      let hb := add_limit hz (reflected_limit hn hh b)
      ((((hc a b (sub_limit hb ha)).sub (hc a b hb)).sub
        (hc a b (sub_limit hz ha))).add (hc a b hz)).const_mul (sign b * sign j)
  refine hs.abs.sqrt.congr' ?_
  filter_upwards [hd] with i hi
  obtain ⟨ht,hb,hl,hq⟩ := hi
  have hsq : (n i:ℝ)^6 * mirror ν (jump (R (n i)) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊ ^ 2 =
      ((n i:ℝ)^3 * mirror ν (jump (R (n i)) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊)^2 := by
    rw [show (6:ℕ) = 3*2 from rfl,pow_mul,mul_pow]
  have hlim := Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ (n i:ℝ)^3)
    (mirror_nonneg ν (jump (R (n i)) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊))
  refine Eq.trans ?_ hlim
  rw [← hsq]
  have hnn : 0 ≤ (n i:ℝ)^6 * mirror ν (jump (R (n i)) j ⌊h*n i⌋₊) ⌊ρ*n i⌋₊ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  conv_rhs => rw [← abs_of_nonneg hnn,long_sq hν ht hb hl hq j]
  simp only [Finset.mul_sum]
  refine congrArg (fun t => Real.sqrt |t|) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  rw [mul_left_comm ((n i:ℝ)^6) (sign b * sign j)]
  simp only [mul_add,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
