module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Stable

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identifying the stationary panel on the fixed subspace gives
coefficient bounds and agreement under every bounded time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (row Kernel Bounds response factor Absolute Separates)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming panel → stationaryPanel
open Gain.Interior (Interval)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {σ : Type*} {F : Filter σ} {K : σ → ℕ} {q : σ → ℕ → Letters A}
    {H : ∀ s, History I (q s)} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {h : ∀ s j S x, 0 < entries (q s j) S x} {hh : ∀ s j, Homogeneous (q s j)}
    {V : σ → ℕ → ∀ l, Word A l → ℝ} {k : ℕ} {d D P r c C γ κ : ℝ} {y B : σ → ℝ}


variable {p : Letters A} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p}

variable [Nonempty A] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {m N L : ℕ} {U : Channel (width m) A}
    {hc : Meet.Mixing.Interior U} {hκ : 0 < κ} {hq : ∀ s j, Lower (q s j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {S T : σ → ℕ} {hs : ∀ s, N ≤ S s}
    {ε η ω : ℝ} {x : σ → ℤ → X}

omit [NormedSpace ℝ X] in
private theorem bounded {f g : σ → X} (hy : ∀ᶠ s in F, 0 < y s)
    (h : (fun s => f s-g s) =O[F] y) : g =O[F] (fun s => ‖f s‖+y s) := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  refine IsBigO.of_bound (1+C) ?_
  filter_upwards [hy,hb.bound] with s hs hu
  rw [Real.norm_of_nonneg hs.le,norm_sub_rev] at hu
  rw [Real.norm_of_nonneg (by positivity)]
  refine (norm_le_norm_sub_add (g s) (f s)).trans ?_
  linarith only [hu,hs,mul_nonneg hC.le (norm_nonneg (f s))]

omit [NormedSpace ℝ X] in
theorem finite_shifts (hy : ∀ᶠ s in F, 0 < y s) {δ : ℝ}
    (h : ∀ t : ℤ, ∃ R > (0:ℝ), ∀ᶠ s in F, ‖x s t-x s 0‖ ≤ δ*‖x s 0‖+R*y s) (n : ℕ) :
    ∃ R > (0:ℝ), ∀ᶠ s in F, ∀ t : ℤ, t.natAbs ≤ n →
      ‖x s t-x s 0‖ ≤ δ*‖x s 0‖+R*y s := by
  choose C hC hc using h
  let Z := Icc (-(n:ℤ)) n
  have hZ : 0 < ∑ t ∈ Z, C t := sum_pos (fun t _ => hC t)
    ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  refine ⟨_,hZ,?_⟩
  filter_upwards [hy,(eventually_all_finset Z).mpr fun t _ => hc t] with s hs hu t ht
  have hmem : t ∈ Z := mem_Icc.mpr ⟨by omega,by omega⟩
  exact (hu t hmem).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (single_le_sum (f := C) (fun i _ => (hC i).le) hmem) hs.le))

variable [F.NeBot] [CompleteSpace X]

theorem Readout.control (w : Readout F ν hc hκ hq E hN hs H K T ε L x y)
    (u : Trends F K H M₀ L₀) (hB : Bounds ν η L k m ω d C)
    (hC : 0 < C) (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc' : c ≤ -log r)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hd : 0 < d) (hk : 2 ≤ k)
    (hp : Lower p κ) (hfix : U.push p = p) (hh₀ : Homogeneous p)
    (h₀ : ∀ S z, 0 < entries p S z) (J : Finset (Probe.Index A))
    (hv : Visible M₀ (fun l => panelAt J h₀ hh₀ (L₀ l)) (γ/2))
    (hM : Rigid M₀ γ) (hγ : 0 < γ) (hγ' : γ < min ω c)
    (hsep : Absolute hfix hh₀ E hN L₀ → Separates M₀ (stationaryPanel hfix hh₀ E hN L₀))
    (hy : PositiveScale F y) {R : ℕ} (hK : K = depth y R) (hR : 8 ≤ γ/2*R)
    (hP : 0 < P) (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (a : ∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s)) :
    (∃ C₁ > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖estimate H K s j‖ ≤ C₁*(‖x s 0‖+y s^((3:ℝ)/2))*exp (γ*j.natAbs)) ∧
    ∀ n : ℕ, ∀ δ > (0:ℝ), ∃ C₂ > (0:ℝ), ∀ᶠ s in F, ∀ t : ℤ, t.natAbs ≤ n →
      ‖x s t-x s 0‖ ≤ δ*‖x s 0‖+C₂*y s^((3:ℝ)/2) := by
  have hγc := hγ'.trans_le (min_le_right _ _)
  have hρ := hy.pos.mono fun _ h => Real.rpow_pos_of_pos h ((3:ℝ)/2)
  have hj := w.kernel u hB hC hD hr (hγ.trans hγc) hc' ho hm hε hd hk hp hfix hh₀ hh e
  obtain ⟨hj₀,habs⟩ := hj 0
  rw [offset_zero] at hj₀
  have hdet := hj₀.detects hγ.le hγ' (hsep habs) (bounded hρ w.origin)
  obtain ⟨⟨_,_,hmv⟩,he,C₁,h₁,hb⟩ := stable hy hK u hr hc' hγ hγc hR hd hD hP
    (by omega) hκ hq hp h₀ hh₀ e a J hv hM (.of_forall fun _ => norm_nonneg _) hdet
  refine ⟨⟨C₁,h₁,hb⟩,fun n δ hδ => finite_shifts hρ (fun t => ?_) n⟩
  exact coherent hmv hM hγ.le hγc h₁ hρ hb he hj₀ (hj t).1 hγ' t w.origin
    (w.translate u.growing t) δ hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
