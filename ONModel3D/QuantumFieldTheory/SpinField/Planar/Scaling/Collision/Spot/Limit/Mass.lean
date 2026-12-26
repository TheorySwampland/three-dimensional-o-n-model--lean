module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Take the lattice limit for a fixed finite family of unit bumps.
The normalization is the product of all their separate grid masses,
including the empty product if one sign is absent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter NonGaussian QFTInfra.Foundation
open Harmonic.Magnetic (mesh)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2}
    {f : Fin k → RealTest} {g : Fin l → RealTest} {δ ε : ℝ}

private theorem mass_prod (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) :
    Tendsto (fun n => ∏ i, gridMass (mesh n) (f i)) atTop (𝓝 (1 : ℝ)) := by
  have hv : Vanishing mesh := Harmonic.Magnetic.vanishing tendsto_id
  have h (i) : Tendsto (fun n => gridMass (mesh n) (f i)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [(hf i).mass] using Critical.tendsto_gridMass hv (f i)
  simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun i _ => h i)

/-- A bound relative to the actual lattice mass gives an eventual
absolute bound against the continuum word. The threshold can depend
on every window. -/
theorem close_of_average (h : Input ν S z μ Δ)
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) (hg : ∀ i, IsUnitBumpAt (g i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop,
      let m := (∏ i, gridMass (mesh n) (f i)) * ∏ i, gridMass (mesh n) (g i)
      |(moment (law ν S z (mesh n)) (List.ofFn f) (List.ofFn g)).re - c n * m| ≤ ε/2 * m) :
    ∀ᶠ n in atTop, dist (c n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε := by
  let m (n : ℕ) := (∏ i, gridMass (mesh n) (f i)) * ∏ i, gridMass (mesh n) (g i)
  let A (n : ℕ) := (moment (law ν S z (mesh n)) (List.ofFn f) (List.ofFn g)).re / m n
  have hm : Tendsto m atTop (𝓝 1) := by
    simpa only [one_mul] using (mass_prod hf).mul (mass_prod hg)
  have ht : Tendsto mesh atTop atBot :=
    Ratio.tendsto_atBot_of_vanishing (Harmonic.Magnetic.vanishing tendsto_id)
  have hw := (Complex.continuous_re.tendsto _).comp
    ((tendsto_moment h.limit (List.ofFn f) (List.ofFn g)).comp ht)
  have ha : Tendsto A atTop (𝓝 (moment μ (List.ofFn f) (List.ofFn g)).re) := by
    simpa only [div_one] using! hw.div hm one_ne_zero
  filter_upwards [hb,hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp ha _ (half_pos hε)] with n hn hp hd
  have hnear : dist (c n) (A n) ≤ ε/2 := by
    rw [dist_comm,Real.dist_eq,div_sub' hp.ne',mul_comm (m n),abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hn
  exact (dist_triangle _ (A n) _).trans_lt
    ((add_lt_add_of_le_of_lt hnear hd).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
