module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Recompute

/-! Two graph measures match when every separated exterior reads the
same scalar on both. For the physical point operator this property
propagates to the next scale with the actual merged source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Spherical.Projection
open Spherical.Projection.Registration
open Network.Flow.Mark (moment word)
open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (join_location)

variable {O : Graph} {r' : ℝ} {i : Fin 2} {y : Point 2}

open Pressure.Convolution (lift project read Carried)
open Pressure.Convolution.Raw (Priced)
open Spherical.Projection.Unroll.Witness (Silent joined)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
variable {j : Cell n} {D : ℝ}
local notation "σ" => (1/(n:ℝ))

open MeasureTheory Filter
open Atlas.Cell (child Digit)
variable {b₀ : ℕ} {f : SpinTest 2} {M p}
    {Y V : N Graph}
local notation "ρ" => (1/((n*b₀:ℕ):ℝ))

def Matches (M : Model F) (p : Grade.Raw l b η C A Δ) (j : Cell n)
    (Y V : N Graph) :=
  ∀ O : Graph, F.Tuned O.word → Plain O.word → Patch.Cut.Packed M O → far M j O →
    ∀ L : Table.Map Graph, Reads M p j O L → N.eval _ Y L = N.eval _ V L

theorem Matches.refl : Matches M p j Y Y := fun _ _ _ _ _ _ _ => rfl

variable (prices : ∀ {I : Type} (v : I → Atlas.Space) (t : Finset I),
    Priced p M v (1/M.radius) t D)
include prices

theorem Matches.silent (hn : 0 < n) (hr : M.radius * σ ≤ 1) (hf : Fit F)
    (hy : Carried (M.Valid Cell.center σ {j}) Y) (hv : Carried (M.Valid Cell.center σ {j}) V)
    (hm : Matches M p j Y V) : Silent M p j (Y-V) := by
  refine ⟨hy.sub hv,?_⟩
  intro O ht hp ho hd
  obtain ⟨L,hL⟩ := readers M p hn hr hf prices ht hp ho hd
  exact ⟨L,hL,by rw [map_sub,_root_.sub_apply,hm O ht hp ho hd L hL,sub_self]⟩

theorem Matches.step (hn : 0 < n) (hb : 2 ≤ b₀) (hM : 5 ≤ M.radius)
    (hr : M.radius * σ ≤ 1) (ht : Fit F) (a : Division (n*b₀))
    (h : Admissible M (1/(n:ℝ)) p.δ) (h' : Admissible M (1/((n*b₀:ℕ):ℝ)) p.δ)
    (y y' : Digit b₀ → N Graph)
    (hy : ∀ w, Matches M p (child j w) (y w)
      ((a.part (child j w)).packet h' f))
    (he : ∀ w (O : Graph) L R, Unroll.Remote M n (child j w).center O →
      Unroll.Raw.Reads M p (child j w) O L R → N.eval _ (y w) L = N.eval _ (y' w) R)
    (hc : ∀ (w : Digit b₀) g, Unroll.Tight M n (child j w).center g → M.Valid Cell.center σ {j} g) :
    Matches M p j (∑ w, y' w) (((a.up hn hb).part j).packet h f) := by
  intro O hs hp ho hd R hR
  have near (w : Digit b₀) := remote hn hb hM hd ho w
  have h₁ : M.radius*ρ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Division.half hn hb) M.radius_pos.le
    linarith only [hh,hr]
  have h₂ : 0 < n*b₀ := Nat.mul_pos hn (by omega)
  choose L hL using fun w => readers M p h₂ h₁ ht prices hs hp ho (near w).1
  rw [regroup a h h' hn hb hM hr ht hp ho hd hR hL,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  have hr' : Unroll.Raw.Reads M p (child j w) O (L w) R :=
    ⟨hL w,fun g hg => hR g (hc w g hg)⟩
  exact (he w O (L w) R (near w).2 hr').symm.trans
    (hy w O hs hp ho (near w).1 (L w) (hL w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
