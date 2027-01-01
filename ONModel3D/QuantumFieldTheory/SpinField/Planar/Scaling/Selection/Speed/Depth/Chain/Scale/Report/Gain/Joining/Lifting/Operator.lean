module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Prediction
import Mathlib.Tactic.Linarith

/-! Linearity survives the limit. A uniform tail bound allows
one to identify the matrix on a different probability law by its
finite readings and then pass to operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)
open Speed.Depth.Radial.Magnetic.Actual.Pin (op_limit)

namespace Frame

variable {f : Frame x F} {N : ℕ} {u : f.Coordinates a N C} {M : F →L[ℝ] F}

theorem operator [FiniteDimensional ℝ F] (u : f.Coordinates a N C)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 2 ≤ k) (hv : f.Crude k c B e) :
    ∃ M : F →L[ℝ] F, Reads u M := by
  choose g hg using sample_limit u hC hc hk hv
  let P : F →ₗ[ℝ] F :=
    { toFun := g
      map_add' := fun z v => tendsto_nhds_unique (hg (z+v))
        (((hg z).add (hg v)).congr fun r => by
          simp only [sample,Coordinates.observe,map_add])
      map_smul' := fun t z => tendsto_nhds_unique (hg (t • z))
        (((hg z).const_smul t).congr fun r => by
          simp only [sample,Coordinates.observe,map_smul]) }
  exact ⟨P.toContinuousLinearMap,hg⟩

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {g : ∀ i, Frame (y i) F} {v : ∀ i, (g i).Coordinates a N C} {R₁ : ι → F →L[ℝ] F}

theorem operator_limit [FiniteDimensional ℝ F] (hC : 0 ≤ C) (hc : 0 < c)
    (hk : 2 ≤ k) (hv : ∀ i, (g i).Crude k c B e)
    (h : Reads u M) (h' : ∀ i, Reads (v i) (R₁ i))
    (ht : ∀ z n, Tendsto (fun i => sample (v i) z n) l (𝓝 (sample u z n))) :
    Tendsto R₁ l (𝓝 M) := by
  apply op_limit
  intro z
  obtain ⟨H,_,hH⟩ := envelope a hc
  let Y := C*H*(B*exp e*‖z‖)
  have hh : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hc))
  have h₀ : Tendsto (fun n : ℕ => Y*exp (-(c/2))^n/(1-exp (-(c/2)))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hh).const_mul Y).div_const
        (1-exp (-(c/2)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by linarith
  obtain ⟨n,hn,hn'⟩ := ((h₀.eventually (gt_mem_nhds hε')).and
    (Metric.tendsto_nhds.mp (h z) _ hε')).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht z n) _ hε'] with i hi
  have hu := (geometric_limit (half_pos hc) (sample_step (v i) hC hH hk (hv i) z)).2
    _ (h' i z) n
  have hj := lt_of_le_of_lt hu hn
  rw [dist_comm] at hj
  exact lt_of_le_of_lt (dist_triangle _ (sample (v i) z n) _)
    (lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (sample u z n) _))
      (by linarith only [hi,hj,hn']))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
