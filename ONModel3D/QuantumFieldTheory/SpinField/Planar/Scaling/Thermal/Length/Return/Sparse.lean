module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster

/-! Thin a triangular realization to distinct dyadic indices. This
gives a single temperature table and a single multiplier function
on the original lattice. The law is sampled on a free tail of the
actual mesh indices, without relabelling distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (UnitFn adjust)
open Collision.Ring (spinUnit link avg)
open FirstZero.Return (Tail)
open FirstZero.Orbit (change law_adjust)
open Harmonic.Magnetic (mesh)
open scoped Topology

structure Sparse (b : ℕ → Band) (u : ℕ → ℕ) (P : FieldLaw 2) (U : Tail) : Prop where
  increasing : StrictMono u
  along : (U.val : Filter ℕ) ≤ map u atTop
  mass : Tendsto (fun i => (2 : ℝ)^(u i) * m (b (u i))) atTop (𝓝 0)
  field : HasFieldLimit atTop (fun i => row (b (u i)) (u i)) P

variable {D : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {U : Tail}
    {S : LatticeFamily}

theorem Origin.sparse (h : Origin D P) : ∃ b u U, Sparse b u P U := by
  obtain ⟨β,v,hv,_,hm,hl⟩ := h
  obtain ⟨k,hk,hu⟩ := strictMono_subseq_of_tendsto_atTop hv
  let u := v ∘ k
  let b := β ∘ k ∘ Function.invFun u
  have he (i : ℕ) : b (u i) = β (k i) := by
    exact congrArg (β ∘ k) (Function.leftInverse_invFun (show Function.Injective u from hu.injective) i)
  let U : Tail := ⟨Ultrafilter.of (map u atTop), (Ultrafilter.of_le _).trans hu.tendsto_atTop⟩
  refine ⟨b,u,U,hu,Ultrafilter.of_le _,?_,?_⟩
  · simp only [he]
    exact hm.comp hk.tendsto_atTop
  simp only [he]
  exact ⟨hl.1.comp hk.tendsto_atTop, fun n f => ⟨(hl.2 n f).1,fun i => (hl.2 n f).2.1 (k i),
    (hl.2 n f).2.2.comp hk.tendsto_atTop⟩⟩

def state (b : ℕ → Band) : Path := fun i => XY.freeState (b i)

def multiplier (b : ℕ → Band) : UnitFn := fun a =>
  rowUnit (b (Nat.log 2 (meshRadius a))) a

theorem multiplier_eq (b : ℕ → Band) (i : ℕ) :
    multiplier b (mesh i) = rowUnit (b i) (mesh i) := by
  rw [multiplier,Harmonic.Magnetic.radius,Nat.log_pow (by decide : 1 < 2)]

theorem spinUnit_adjust (b : ℕ → Band) (d : Spacing) (i : ℕ) :
    spinUnit (adjust d (multiplier b)) i = d.val * spinUnit (rowUnit (b i)) i := by
  simp only [spinUnit,adjust,multiplier_eq]

theorem link_adjust (b : ℕ → Band) (d : Spacing) (n : ℕ) (i j : Site) :
    link (state b n) (adjust d (multiplier b)) n i j =
      d.val^2 * link (XY.freeState (b n)) (rowUnit (b n)) n i j := by
  rw [link,link,spinUnit_adjust,mul_pow,mul_assoc]
  rfl

theorem avg_adjust (b : ℕ → Band) (d : Spacing) (n : ℕ) (x : QFTInfra.Foundation.Point 2)
    (r : ℝ) (i : Site) :
    avg n x r (link (state b n) (adjust d (multiplier b)) n i) =
      d.val^2 * avg n x r (link (XY.freeState (b n)) (rowUnit (b n)) n i) := by
  simp only [avg,link_adjust,← Finset.mul_sum,mul_div_assoc]

theorem lawAt_eq (hS : IsRawField S) (b : ℕ → Band) (d : Spacing) (i : ℕ) :
    lawAt (state b) S (adjust d (multiplier b)) i = change d (row (b i) i) := by
  rw [lawAt,law_adjust _ hS,row,mesh_eq]
  change _ = change d ((XY.freeState (b i)).map (latticeField (rowUnit (b i)) (mesh i)))
  rw [← (lattice_scaled hS (rowUnit (b i))).eq_latticeField]
  simp only [law,multiplier_eq]
  rfl

theorem Sparse.eventually (h : Sparse b u P U) {p : ℕ → Prop}
    (hp : ∀ᶠ i in atTop, p (u i)) : ∀ᶠ n in (U.val : Filter ℕ), p n :=
  (eventually_map.mpr hp).filter_mono h.along

theorem Sparse.limit (h : Sparse b u P U) (hS : IsRawField S) (d : Spacing) :
    HasFieldLimit (U.val : Filter ℕ) (lawAt (state b) S (adjust d (multiplier b))) (change d P) := by
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := d.val))
  constructor
  · refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) h.along
    simp only [Function.comp_def,lawAt_eq hS]
    exact hl.1
  intro n f
  refine ⟨(hl.2 n f).1,fun i => (lattice_scaled hS (adjust d (multiplier b))).integrable _ _
    (OrderedPhase.continuous_product f),?_⟩
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) h.along
  simp only [Function.comp_def,lawAt_eq hS]
  exact (hl.2 n f).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
