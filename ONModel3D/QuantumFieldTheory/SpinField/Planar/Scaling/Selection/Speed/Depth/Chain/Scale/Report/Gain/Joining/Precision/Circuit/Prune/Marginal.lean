module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Split

/-! Eliminate all unread parent coordinates at fixed exterior letters, zeroing every branch that tries to charge an unused difference row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
variable [Fintype C] (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "L₀" => (fun _ : Site => K)

def Reads (I : Finset Site) (f : Words C A → ℝ) :=
  ∀ a b : Words C A, (∀ i : ↥A, i.val ∈ I → a i = b i) → f a = f b

def reduced (h : I ⊆ A) (D : Finset Site) (x : Words C X) (a : Words C A) :=
  if D ⊆ I ∧ padded I pad a then row pad P K x D (Roster.pull h a) else 0

theorem marginal (h : I ⊆ A) {D : Finset Site} (hd : D ⊆ A)
    (x : Words C X) (f : Words C A → ℝ) (hf : Reads I f) :
    (∑ a, row pad P K x D a * f a) =
      ∑ a, reduced pad P K h D x a * f a := by
  let e := (split h C).symm
  rw [← e.sum_comp,← e.sum_comp (fun a => reduced pad P K h D x a * f a),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have he (b : Words C (A \ I)) : f (e (a,b)) = f (e (a,fun _ => pad)) := by
    refine hf _ _ (fun i hi => ?_)
    exact congrFun ((in_part h a b).trans (in_part h a (fun _ => pad)).symm) ⟨i.val,hi⟩
  have hx (b : Words C (A \ I)) : row pad P K x D (e (a,b)) =
      row pad P K x D b * row pad P K x D a := by
    rw [row_split pad P K x D _ h,out_part,in_part]
  have hr (b : Words C (A \ I)) :
      reduced pad P K h D x (e (a,b)) =
        if D ⊆ I ∧ b = (fun _ => pad) then row pad P K x D a else 0 := by
    rw [reduced,padded,out_part,in_part]
    split_ifs <;> rfl
  simp only [hx,hr,he,← sum_mul,row_sum,spare hd]
  by_cases hD : D ⊆ I <;> simp [hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
