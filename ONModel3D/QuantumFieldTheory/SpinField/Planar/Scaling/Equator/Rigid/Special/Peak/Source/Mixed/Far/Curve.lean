module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Far.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the spectator plane at unit height. Sharing a short time
displacement between the two readings gives the scalar time derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far

open Filter MeasureTheory Set Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Insertion (axisSite axisPoint)
open Selection.Threshold (Fiber)
open Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {Y Z : ℕ → Observable} {x y : H} {a b B : ℝ}
    {r q : ℕ → ℕ}


variable [CompleteSpace H] [CompleteSpace P.E]
    (v : Fin m → Symbol) (A : Table u ν t X)
    (hfree : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hN : E.N = terminal ∘ t) (hX : E.X = X)
    (hp : Probe.approaches u t p (fun j => z j - axisPoint 1))
    (hl : Tendsto (fun i => (r i:ℝ)/E.N i) u (𝓝 (1/128)))
    (hd : Priced ↑u r (distant ν t X v p) B) (hb : 256*E.b < 1/2)
    (hz : Function.Injective (Fin.cons 0 z))

include hfree ht hN hX hp hl hd hb hz

set_option maxHeartbeats 650000 in
theorem result (hy : Reading E.C E.N E.j (distant ν t X v p) 1 y) :
    E.mixed 1 (Fin.elim0 : Fin 0 → Mark) 0 y = A.H _ (Fin.cons none v) (Fin.cons 0 z) := by
  obtain ⟨x,hx,_⟩ := E.planes.reads E.positive E.ratio E.setup.positive E.setup.priced
    (show 32*E.b ≤ 1 by linarith)
  rw [E.empty (by linarith) _ _ hx]
  have he : (fun j => axisPoint 1 + (z j - axisPoint 1)) = z := funext fun j => by abel
  have hm := value E v A hfree ht hN hX hp hl hd (by linarith : E.b < 1) (by norm_num)
    hx hy (by rw [he]; exact hz)
  rwa [he] at hm

set_option maxHeartbeats 650000 in
theorem curve (hx : Scalar u t X)
    (hy : ∀ s ≥ (1/2:ℝ), Reading E.C E.N E.j (distant ν t X v p) s (E.p (s-1/2) y)) :
    (fun a : ℝ => E.mixed (1/2) (Fin.elim0 : Fin 0 → Mark) 0 (E.p (1/2-a) (E.p (1-1/2) y)))
      =ᶠ[𝓝 0] (fun a => A.H _ (Fin.cons none v) (Fin.cons (a • QFTInfra.CFT.axis 2) z)) := by
  obtain ⟨x,hr,hx'⟩ := E.planes.reads E.positive E.ratio E.setup.positive E.setup.priced
    (show 32*E.b ≤ 1/2 by linarith)
  have hw : ∀ᶠ a : ℝ in 𝓝 0, ∀ j, a • QFTInfra.CFT.axis (d := 2) 2 ≠ z j := by
    refine eventually_all.mpr fun j =>
      (continuousAt_id.smul continuousAt_const).eventually_ne ?_
    change (0:ℝ) • QFTInfra.CFT.axis 2 ≠ z j
    rw [zero_smul]
    exact fun h => (Fin.cons_injective_iff.mp hz).1 ⟨j,h.symm⟩
  filter_upwards [hw,gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with a hn ha
  let s := 1-a/2
  have hs : 1/2 ≤ s := by dsimp [s]; linarith
  have he : (Fin.cons (0 : Point 2) (fun j => axisPoint s + (z j - axisPoint 1)) :
      Config 2 (m+1)) = fun j => -(a • QFTInfra.CFT.axis 2) + (Fin.cons (a • QFTInfra.CFT.axis 2) z : Config 2 (m+1)) j := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ]
      have hs' : axisPoint s = axisPoint 1 - a • QFTInfra.CFT.axis 2 := by
        funext j
        by_cases hj : j = 2
        · subst j
          simp [axisPoint,s,QFTInfra.CFT.axis]
          ring
        simp [axisPoint,QFTInfra.CFT.axis,hj]
      rw [hs']
      abel
  have hi : Function.Injective (Fin.cons (a • QFTInfra.CFT.axis 2) z) :=
    Fin.cons_injective_iff.mpr ⟨by rintro ⟨j,hj⟩; exact hn j hj.symm,
      (Fin.cons_injective_iff.mp hz).2⟩
  have hm := value E v A hfree ht hN hX hp hl hd (by linarith : E.b < s) (by linarith)
    (hx' s hs) (hy s hs) (by rw [he]; exact fun _ _ h => hi (add_left_cancel h))
  rw [he,A.translate ht hfree hx _ hi] at hm
  rw [E.empty hb _ _ hr,← E.heats.add _ _ (by linarith) (by norm_num),
    show 1/2-a+(1-1/2) = s-1/2+(s-1/2) by dsimp [s]; ring,
    E.heats.add _ _ (by linarith) (by linarith),E.heats.symmetric _ (by linarith)]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far
end
