module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Delay
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Evaluate the boundary columns at a common horizon while retaining the actual integer shift of each shell. The discrepancy is charged once for each color and each template coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open WordJet

variable [Fintype κ]

section
variable (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J) (O : Space J →ₗ[J] J)
    (u : Column J) (a : Color J) (g : Sphere) (c : Fin 2)

def transfer (i : κ) (T : ℕ) := action b L G g i (column F u a g c T)

def fixed (n T : ℕ) : J :=
  halo F b L G O u g c n - ∑ d, husk F b L G O u g n d * change F u a (F.sink n g) c d T +
    ∑ i, stem F b L G O u g n i * transfer F b L G u a (F.sink (n+1) g) c i T

def boundary (T : ℕ) : J := ∑ n ∈ range T, fixed F b L G O u a g c n T

end

structure Tracked (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (O : Space Direction →ₗ[Direction] Direction)
    (u : Column Direction) (a : Color Direction) (g : Sphere) (c : Fin 2)
    (k T : ℕ) (A ε : ℝ) : Prop where
  points : ∀ n < T, ∀ d, Decayed k T n A ε (husk F b L G O u g n d)
  fronts : ∀ n < T, ∀ i, Decayed k T n A ε (stem F b L G O u g n i)
  changes : ∀ n < T, ∀ d, Delayed k T A ε (change F u a (F.sink n g) c d)
  inputs : ∀ n < T, ∀ i, Delayed k T A ε (transfer F b L G u a (F.sink (n+1) g) c i)

variable {F} {b : Book κ} {k T : ℕ} {A ε : ℝ} {L O : Space Direction →ₗ[Direction] Direction}
    {G : Sphere → Matrix κ κ Direction} {u : Column Direction}
    {a : Color Direction} {g : Sphere} {c : Fin 2}

local notation "X" => fixed F b L G O u a g c
local notation "Y" => shell F b L G O u a g c

theorem Tracked.single (h : Tracked F b L G O u a g c k T A ε)
    (he : 0 ≤ ε) (n : ℕ) (hn : n < T) :
    testNorm k 1 (X n T - Y n (T-n)) ≤ (2+(Fintype.card κ:ℝ))*(2*A*ε) := by
  have hu := delays (h.points n hn) (h.changes n hn) he (Nat.sub_le T n) (by omega)
  have hv := delays (h.fronts n hn) (h.inputs n hn) he
    (show T-n-1 ≤ T by omega) (by omega)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hu
  rw [fixed,shell]
  simp only [transfer,action_read] at hv ⊢
  rw [show ∀ p q r s t : Direction, p-q+r-(p-s+t) = (r-t)-(q-s) by intros; abel]
  exact (map_sub_le_add ..).trans ((add_le_add hv hu).trans_eq (by ring))

theorem Tracked.price (h : Tracked F b L G O u a g c k T A ε) (he : 0 ≤ ε)
    (h₀ : O (column F u a g c T) = ∑ n ∈ range T, Y n (T-n)) :
    testNorm k 1 (boundary F b L G O u a g c T - O (column F u a g c T)) ≤
      (T:ℝ)*((2+(Fintype.card κ:ℝ))*(2*A*ε)) := by
  rw [boundary,h₀,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans ((sum_le_sum fun i hi =>
    h.single he i (mem_range.mp hi)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
