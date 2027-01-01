module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Limit

/-! Pointwise convergence of the unmarked activity and its isolated lift suffices on every finite packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration Calibration Turn
open Acceleration.Support (Space)
open Cluster (Scheme)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Topology Classical

variable {κ ι : Type} {F : Frame κ} {u r q H δ : ℝ} {m a : ℕ}
    {f : Filter ι} {X Y : Finset Site} {D : Finset (Finset Site)}
    {x' : ι → Bundle.Pair F u r} {x : Bundle.Pair F u r}

structure Coordinates (q : ℝ) (f : Filter ι)
    (x' : ι → Bundle.Pair F u r) (x : Bundle.Pair F u r) : Prop where
  support : ∀ X, Tendsto (fun j => Bundle.view F u r (q^2) X (x' j).1) f
    (𝓝 (Bundle.view F u r (q^2) X x.1))
  slot : ∀ z, Tendsto (fun j => (x' j).2 z) f (𝓝 (x.2 z))

private theorem cast_limit (e : X = Y) (T : Bundle.Pair F u r →L[ℝ] Space F u r X)
    (hT : Tendsto (fun j => T (x' j)) f (𝓝 (T x))) :
    Tendsto (fun j => Cluster.castMap e T (x' j)) f (𝓝 (Cluster.castMap e T x)) := by
  subst Y
  exact hT

theorem Coordinates.entry (hx : Coordinates q f x' x) (m : ℕ) (H : ℝ)
    (D : Finset (Finset Site)) (X : Finset Site) :
    Tendsto (fun j => Cluster.entry F u r q m H D X (x' j)) f
      (𝓝 (Cluster.entry F u r q m H D X x)) := by
  by_cases h : Register.Isolated m H D X
  · simp only [Cluster.entry,dite_eq_left h]
    refine cast_limit _ _ ?_
    exact ((Support.toSingle r).continuous.tendsto _).comp (hx.slot (Register.anchor X))
  simp only [Cluster.entry,dite_eq_right h]
  exact cast_limit _ _ (hx.support X)

variable (g : Scheme F u r H δ m a) (η : Wide)

theorem Coordinates.marked (hx : Coordinates q f x' x) {w : Draw.Mark D}
    (hc : Draw.Cluster m H w) :
    Tendsto (fun j => part g η q (x' j) hc rfl) f (𝓝 (part g η q x hc rfl)) :=
  (((Draw.placement g hc.1 w).product η g.protect g.small).cont.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => hx.entry m H D (Cluster.site hc.1 i))

theorem Coordinates.plain (hx : Coordinates q f x' x)
    (hc : Register.Cluster m H D) (hy : Register.output m D = Y) :
    Tendsto (fun j => Raise.part g η q (x' j) hc hy) f (𝓝 (Raise.part g η q x hc hy)) := by
  subst Y
  exact (((Cluster.layout g hc.1).product η g.protect g.small).cont.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => hx.entry m H D (Cluster.site hc.1 i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
