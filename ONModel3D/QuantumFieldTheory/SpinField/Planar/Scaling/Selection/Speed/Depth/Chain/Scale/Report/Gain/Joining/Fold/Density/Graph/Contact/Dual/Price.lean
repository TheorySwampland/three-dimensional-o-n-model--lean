module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Dual.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Rate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A common horizon replaces the actual remaining depth in both inner columns. The estimate applies to the integrated observations, with the same delayed tails as the uncut point column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

section
variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)
    (b : Book κ) (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (g : Sphere) (X : Space J)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable [Fintype κ] (u : Column J) (a : Color J)
    (A : Sphere → Fin 2 → Space J →ₗ[J] J) (c : Fin 2)

def closed (n T : ℕ) :=
  direct F b L G g X u A c n -
    (∑ d, husk F b L G (against L X) u g n d * change F u a (F.sink n g) c d T) +
    ∑ i, stem F b L G (against L X) u g n i *
      transfer F b L G (F.sink (n+1) g) u a A c T i

end

open WordJet
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ} {g : Sphere} {L : Space Direction →ₗ[Direction] Direction}
    {G : Sphere → Matrix κ κ Direction}
    {Y : Space Direction} {v : Column Direction} {a₀ : Color Direction}
    {U : Sphere → Fin 2 → Space Direction →ₗ[Direction] Direction}
    {c : Fin 2} {k T : ℕ} {Z ε : ℝ}

structure Traced (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (g : Sphere) (Y : Space Direction)
    (v : Column Direction) (a₀ : Color Direction)
    (U : Sphere → Fin 2 → Space Direction →ₗ[Direction] Direction)
    (c : Fin 2) (k T : ℕ) (Z ε : ℝ) : Prop where
  points : ∀ n < T, ∀ d, Decayed k T n Z ε (husk F b L G (against L Y) v g n d)
  fronts : ∀ n < T, ∀ i, Decayed k T n Z ε (stem F b L G (against L Y) v g n i)
  changes : ∀ n < T, ∀ d, Delayed k T Z ε (change F v a₀ (F.sink n g) c d)
  inputs : ∀ n < T, ∀ i, Delayed k T Z ε
    (fun m => transfer F b L G (F.sink (n+1) g) v a₀ U c m i)

local notation "C" => closed F b L G g Y v a₀ U c
local notation "S" => contribution F b L G g Y v a₀ U c

theorem Traced.single (h : Traced F b L G g Y v a₀ U c k T Z ε)
    (he : 0 ≤ ε) (n : ℕ) (hn : n < T) :
    testNorm k 1 (C n T - S n (T-n)) ≤ (2+(Fintype.card κ:ℝ))*(2*Z*ε) := by
  have hu := delays (h.points n hn) (h.changes n hn) he (Nat.sub_le T n) (by omega)
  have hv := delays (h.fronts n hn) (h.inputs n hn) he
    (show T-n-1 ≤ T by omega) (by omega)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hu
  rw [closed,contribution]
  rw [show ∀ p q r s t : Direction, p-q+r-(p-s+t) = (r-t)-(q-s) by intros; abel]
  exact (map_sub_le_add ..).trans ((add_le_add hv hu).trans_eq (by ring))

theorem Traced.price (h : Traced F b L G g Y v a₀ U c k T Z ε)
    (he : 0 ≤ ε)
    (h₀ : measured F L g v a₀ U c T Y = ∑ n ∈ range T, S n (T-n)) :
    testNorm k 1 ((∑ n ∈ range T, C n T) - measured F L g v a₀ U c T Y) ≤
      (T:ℝ)*((2+(Fintype.card κ:ℝ))*(2*Z*ε)) := by
  rw [h₀,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans ((sum_le_sum (fun i hi =>
    h.single he i (mem_range.mp hi))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
