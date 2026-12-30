module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.System
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single unmarked special charge on every larger input
suffices on the given grid. No radius or wall constant in this
reduction depends on the particular filtered realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

open Axis.Purity.Insert (Grid Column)
open Axis.Purity (frame)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection
open UniqueCFT.Entropy.Pressure (heat)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "H₀" => Hilbert hν (nested_le u hW) g.tends
local notation "P₀" => fiber d.heated I hI
local notation "C₀" => frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)


open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (sample_mul)
open Thermal.Exclusion.Delete.Exterior.Shell (Contours)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Window (budget)

local notation "S₀" => motion d.stage d.heated I hI
local notation "p₀" => heat d.space.clock
local notation "wave₀" => Contour.wave (inversion d.speed) (scaling d.speed) p₀

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) {a D : ℝ}

local notation "E₀" => physical g c hn hW d I hI hN K hb hr hA hx

def Unmarked (a D : ℝ) (v w : H₀) : Prop :=
  ∀ (r : ℕ → ℕ) (b A : ℝ) (X : ℕ → Observable)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A), 32*b < D →
    (physical g c hn hW d I hI hN K hb hr hA hx).Balance a D
      (Fin.elim0 : Fin 0 → Mark) 0 v w

def Charged : Prop :=
  ∀ a D, 0 < D → 2^14*D < a/4 → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : H₀, ∃ w,
    HasDerivAt (wave₀ a x) w t ∧
      Unmarked g c hn hW d I hI hN K a D (wave₀ a x t) w

set_option maxHeartbeats 1200000 in
theorem marked_outer {v w : H₀} (hd : 32*(192*b) < D) (ht : 128*D < a/4)
    (h : Unmarked g c hn hW d I hI hN K a D v w) :
    (E₀).Outer a D (E₀).middle v w := by
  let E := E₀
  have hb' : 0 < 192*b := by positivity
  intro Z B hB hp
  let F := physical g c hn hW d I hI hN K hb' E.middle_ratio hB hp
  have hd' : 32*F.b < D := hd
  have he : ∀ T : Table, F.family T = E.family (T*Z) := by
    intro T
    funext i
    rw [F.family_apply,E.family_apply]
    change E.family Z i * E.mesh.read E.free T i = _
    rw [E.family_apply,mul_assoc]
    apply congrArg (E.X i * ·)
    simp only [Selection.Network.Mobius.Table.Mesh.read,sample_mul]
    exact mul_comm _ _
  have hf (T : Table) : F.test (a/4) T = E.test (a/4) (T*Z) := by
    rw [Experiment.test,he]
    rfl
  let μ : Fin 0 → Mark := Fin.elim0
  let z : Config 2 0 := 0
  refine ⟨F.response (a/4) μ z v,⟨?_,?_⟩,?_⟩
  · exact fun _ hy => F.continuous_response (F.empty_shell ht hd' hy) μ v
  · intro y hy i j
    refine (F.single_limit ht hd' hy v i j).congr fun e => ?_
    exact DFunLike.congr_fun (hf _) v
  · have h₀ : F.Balance a D μ z v w := h E.middle _ B _ hb' E.middle_ratio hB hp hd'
    unfold Experiment.Balance at h₀
    unfold μ z at h₀
    rw [F.test_empty (by linarith only [hd',ht, F.positive]),hf,one_mul] at h₀
    exact h₀

set_option maxHeartbeats 1000000 in
theorem contours_at {k : ℕ} (hk : 2^32 < Mixing.factor k)
    (hrd : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready (Mixing.factor k) t)
    (h : Charged g c hn hW d I hI hN K) : Contours C₀ S₀ N (budget K.M) k := by
  intro b hb r hr X A hA hx _ x _
  let E := physical g c hn hW d I hI hN K hb hr hA hx
  have ha := mul_pos (Mixing.factor_pos k) hb
  have hv : E.Varies (Mixing.factor k) (E.j x) := by
    refine E.varies hk hrd ?_
    intro t ht
    have hd : 0 < 8192*b := by positivity
    have hh : 2^14*(8192*b) < Mixing.factor k*b/4 := E.slot_gap hk
    obtain ⟨w,hw,he⟩ := h _ _ hd hh t ht (E.j x)
    exact ⟨w,hw,marked_outer (D := 8192*b) (a := Mixing.factor k*b) g c hn hW d I hI hN K hb hr hA hx
      (by linarith only [hb]) (by linarith only [hh,hb]) he⟩
  exact E.contour hk hrd hv ((S₀).terminal (2*(Mixing.factor k*b)) x)
    (Contour.terminal d.stage d.heated I hI (Mixing.factor k*b) x) (Contour.initial d.stage d.heated I hI ha x)

def Admissible (k : ℕ) : Prop :=
  2^32 < Mixing.factor k ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, Ready (Mixing.factor k) t

theorem admissible : ∀ᶠ k in atTop, Admissible k := by
  have h := Thermal.Exclusion.Delete.Exterior.Shell.Flux.factor_top
  exact h.eventually ((eventually_gt_atTop _).and
    Thermal.Exclusion.Delete.Exterior.Shell.Flow.ready)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
