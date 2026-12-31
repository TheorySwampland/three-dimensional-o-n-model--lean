module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Covariance

/-! The number of inputs is preserved by displacement
but the two finite index types are only propositionally
equal. Transport the product across this equality once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)
open Register (source move move_card isolated_move)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (displace)
variable {z : Site} {X' Y' : Finset Site}


theorem parallel {n n' : ℕ} {P : Fin n → Finset Site} {P' : Fin n' → Finset Site}
    {v : ℝ} (L : Support.Layout F u v r r P Y) (R : Support.Layout F u v r r P' Y')
    (k : Fin n → Site) (η : Wide) (ha : 1 ≤ F.protect) (hu : u < 1/2)
    (e : n = n') (ht : Register.shift z Y = Y')
    (hs : ∀ i, Register.shift (k i) (P i) = P' (Fin.cast e i))
    (hz : ∀ i, R.scale (Fin.cast e i) = L.scale i)
    (hc : ∀ i, (L.scale i).val • (r • embed (k i)) + R.center (Fin.cast e i) =
      L.center i + r • embed z)
    (x : ∀ i, Space F u r (P i)) (y : ∀ i, Space F u r (P' i))
    (hy : ∀ i, y (Fin.cast e i) = displace (hs i) (x i)) :
    R.product η ha hu y = displace ht (L.product η ha hu x) := by
  subst n'
  have hh : Support.Layout.Aligned L R k z := ⟨ht,hs,hz,hc⟩
  have he : y = fun i => displace (hh.source i) (x i) := funext hy
  rw [he]
  exact Support.Layout.product_slide L R k hh η ha hu x

theorem cast_slide {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = X') (e' : Y = Y') (hz : Register.shift z X' = Y') (h₀ : Register.shift z X = Y)
    (U : G →L[ℝ] Space F u r X) (V : G →L[ℝ] Space F u r Y)
    (x : G) (hv : V x = displace h₀ (U x)) :
    castMap e' V x = displace hz (castMap e U x) := by
  subst X' Y'
  exact hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
