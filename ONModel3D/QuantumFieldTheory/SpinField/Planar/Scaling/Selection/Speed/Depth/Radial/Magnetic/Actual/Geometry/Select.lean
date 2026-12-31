module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Read every right chain on the selected interval, starting from
the site one step before the first requested reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Meet.Weight (actual)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem chain_at {a r s : ℕ} (h : a+(r+1) = s) (y : ℕ → Letters A) (j : ℕ) :
    chain y a j = layers y s ((j:ℤ)-r) := by
  unfold chain layers move
  congr 1
  omega

theorem covered_windows (ht : Track l₀ w K v (layers y) κ)
    (ha : ∀ᶠ s in l₀, a s + (R s+1) = s)
    (h : ∀ᶠ s in l₀, Covered ν hc y ε L s (R s)) :
    Interior.Windows l₀ ν hc (fun s => chain y (a s)) κ ε L R := by
  apply Interior.windows
  · intro s j
    simpa only [chain,layers,move,add_zero,Int.toNat_natCast] using
      ht.floor (a s+(j+1)) 0
  · filter_upwards [ha,h] with s hs hh j hj
    rw [chain_at hs]
    exact (hh ((j:ℤ)-R s) (by omega)).2 _ (Nat.sub_le _ _)
  filter_upwards [ha,h] with s hs hh j hj
  rw [chain_at hs,chain_at hs,show ((↑(j+1 : ℕ):ℤ)-R s) = (j:ℤ)-R s+1 by omega]
  exact (hh ((j:ℤ)-R s) (by omega)).1

open Chain.Scale.Report.Gain.Interior (Available)

theorem inner_depth (hw : PositiveScale l₀ w) (ho : window w =o[l₀] fun s => (R s:ℝ))
    (T : ℕ) : ∀ᶠ s in l₀, 8*depth w T s+8 ≤ R s := by
  have hb := (ho.const_mul_left (8*((T:ℝ)+1)+8)).bound one_pos
  filter_upwards [hw.large,hw.upper_depth T,hb] with s hs hd ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at ht
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hs,hd,(le_abs_self _).trans ht]

theorem choose (hw : PositiveScale l₀ w) (hJ : Common l₀ w J)
    (hlip : ∀ i j, J i ≤ (Nat.dist i j:ℝ) + J j)
    (hv : Available ν hc ε l₀ w (layers y)) (ht : Track l₀ w K v (layers y) κ)
    (N L : ℕ) : ∃ R S a, Chosen ν hc ε κ L l₀ w y N R S a := by
  obtain ⟨R,hR,ho,hmax⟩ := covered_radius hw hJ hv ht L
  let S := fun s => R s+2*N+4+2*R s+⌈exp (2*R s)⌉₊
  let a := fun s => s-(R s+1)
  have hr := hR.mono fun _ h => h.1
  have ha := placed hJ hr
  have htop := radius_top hw ho
  have hle (s : ℕ) : R s ≤ S s := by unfold S; omega
  refine ⟨R,S,a,ha,htop,tendsto_atTop_mono hle htop,fun s => ?_,
    placed_spans hJ hr ha,Eventually.of_forall fun s => ?_,
    covered_windows ht ha (hR.mono fun _ h => h.2),ho,fun T => ?_⟩
  · unfold S
    omega
  · refine ⟨by unfold S; omega,by unfold S; omega,?_⟩
    have he : ⌈exp (2*R s)⌉₊ ≤ S s := by unfold S; omega
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr he).trans (le_add_of_nonneg_left zero_le_one))
  filter_upwards [inner_depth hw ho T,hR,ha] with s hs hR' ha' j hj
  obtain ⟨hle',hfit⟩ := hR'.slide (t := depth w T s) (j := j) (by omega) hlip (by omega)
  exact hmax _ _ hle' hfit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
