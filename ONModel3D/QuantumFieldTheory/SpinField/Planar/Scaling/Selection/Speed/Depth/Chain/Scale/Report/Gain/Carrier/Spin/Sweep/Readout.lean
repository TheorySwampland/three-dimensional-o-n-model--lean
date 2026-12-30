module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Trend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Physical
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One prediction horizon suffices at every fixed translate.
All these finite response kernels converge to the same stationary panel. -/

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
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (row Kernel Bounds response factor Absolute)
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

def offset (K : σ → ℕ) (t : ℤ) (s : σ) := (t+K s).toNat

theorem offset_zero (K : σ → ℕ) : offset K 0 = K := by
  funext s
  rw [offset,zero_add,Int.toNat_natCast]

theorem offset_room {T : σ → ℕ} (hK : Tendsto K F atTop) (hT : ∀ᶠ s in F, 2*T s ≤ K s) (t : ℤ) :
    Tendsto (offset K t) F atTop ∧ ∀ᶠ s in F, T s ≤ offset K t s ∧
      K s ≤ 2*offset K t s ∧ 2*offset K t s ≤ 3*K s ∧
      offset K t s+T s ≤ 2*K s ∧ (offset K t s:ℤ) = t+K s := by
  constructor
  · refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (n+t.natAbs))] with s hs
    unfold offset
    omega
  filter_upwards [hT,hK.eventually (eventually_ge_atTop (2*t.natAbs))] with s hs ht
  unfold offset
  omega

variable [Nonempty A] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {m N L : ℕ} {U : Channel (width m) A}
    {hc : Meet.Mixing.Interior U} {hκ : 0 < κ} {hq : ∀ s j, Lower (q s j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {S T : σ → ℕ} {hs : ∀ s, N ≤ S s}
    {ε η ω : ℝ} {x : σ → ℤ → X}

def current (hc : Meet.Mixing.Interior U) (hκ : 0 < κ)
    (hq : ∀ s j, Lower (q s j) κ) (E : Detector A X) (hN : E.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (H : ∀ s, History I (q s)) (W T : σ → ℕ) (s : σ) :=
  row hc hκ (hq s) (hs s) E hN (W s) (T s) (H s).L

structure Readout (F : Filter σ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ)
    (E : Detector A X) (hN : E.sites ⊆ box N) (hs : ∀ s, N ≤ S s)
    (H : ∀ s, History I (q s)) (K T : σ → ℕ) (ε : ℝ) (L : ℕ) (x : σ → ℤ → X) (y : σ → ℝ) : Prop where
  growing : Tendsto T F atTop
  room : ∀ᶠ s in F, 2*T s ≤ K s ∧ T s+2*N+4 ≤ S s
  interval : ∀ t : ℤ, ∀ᶠ s in F, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
    Interval ν hc κ ε L (T s) b a δ p (fun j => q s (offset K t s+j))
  reads : ∀ t : ℤ, ∀ b : σ → ℤ → I → ℝ,
    (∀ᶠ s in F, ∀ i < offset K t s+T s, b s ((i:ℤ)-offset K t s) = solve (H s).M (H s).b i) →
    (fun s => x s t-response (offset K t s)
      (current hc hκ hq E hN hs H (offset K t) T s) (b s)) =O[F] fun s => y s^((3:ℝ)/2)

variable (w : Readout F ν hc hκ hq E hN hs H K T ε L x y)

omit [Nonempty A] in
include w in
theorem Readout.origin :
    (fun s => x s 0-response (K s) (current hc hκ hq E hN hs H K T s)
      (estimate H K s)) =O[F] fun s => y s^((3:ℝ)/2) := by
  have h₀ := w.reads 0
  rw [offset_zero] at h₀
  exact h₀ (estimate H K) (.of_forall fun s i _ => by rw [estimate,sub_add_cancel,Int.toNat_natCast])

omit [Nonempty A] in
include w in
theorem Readout.translate (hK : Tendsto K F atTop) (t : ℤ) :
    (fun s => x s t-response (offset K t s) (current hc hκ hq E hN hs H (offset K t) T s)
      (recenter (K s) (estimate H K s) t)) =O[F] fun s => y s^((3:ℝ)/2) := by
  refine w.reads t _ ?_
  filter_upwards [(offset_room hK (w.room.mono fun _ h => h.1) t).2] with s hs i hi
  obtain ⟨_,_,_,h₀,h₁⟩ := hs
  have h₂ : (t+((i:ℤ)-offset K t s)).natAbs ≤ K s := by omega
  rw [recenter,ite_eq_left h₂,estimate,show (t+((i:ℤ)-offset K t s)+K s).toNat = i by omega]

variable [F.NeBot] [CompleteSpace X]

include w in
theorem Readout.kernel (u : Trends F K H M₀ L₀) (hB : Bounds ν η L k m ω d C)
    (hC : 0 < C) (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc₀ : 0 < c) (hc' : c ≤ -log r)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hd : 0 < d) (hk : 2 ≤ k)
    (hp : Lower p κ) (hfix : U.push p = p) (hh₀ : Homogeneous p)
    (hh : ∀ s j, Homogeneous (q s j))
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s)) (t : ℤ) :
    Kernel F (offset K t) (current hc hκ hq E hN hs H (offset K t) T)
      (stationaryPanel hfix hh₀ E hN L₀) (min ω c) (factor E hN I C D) ∧
      Absolute hfix hh₀ E hN L₀ := by
  obtain ⟨hw,he⟩ := offset_room u.growing (w.room.mono fun _ h => h.1) t
  obtain ⟨hw',hv⟩ := u.center hw (he.mono fun _ h => h.2.2.1)
  refine hB.kernel hfix hh₀ E hN hc hκ hq hs (fun s => (H s).L) L₀ hC.le hD.le
    ho hm hε hc₀ hd hk hp hw w.growing ?_ (w.interval t) hh ?_ hw' hv
  · exact (he.and w.room).mono fun _ h => ⟨h.1.1,h.2.2⟩
  filter_upwards [columns hr hc' hD e,he] with s h₁ h₂ j hj i hi z
  exact h₁ j (hj.trans h₂.2.2.1) i hi z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
