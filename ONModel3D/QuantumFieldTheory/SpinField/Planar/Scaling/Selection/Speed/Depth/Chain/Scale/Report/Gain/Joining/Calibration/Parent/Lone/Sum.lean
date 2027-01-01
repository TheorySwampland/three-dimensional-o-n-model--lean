module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Cross

/-! Sum the actual draws before taking the exterior observation. The
vacuum edit occurs exactly once, independently of the child chosen for the occupied term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone vacuum)
open Precision.Raise (child_free child_cover Tracks)
open Cluster (Scheme child)
open Lag (Collar)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Turn
open Precision.Circuit (Full Controlled scattered)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J T : ℝ}
    {η : Wide} {m n k : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A)
    (x : Bundle.Pair F u r) (q : ℝ)
    {M : Finset Site} {S : Finset (Finset Site)} {P : Site → Word A m → Law A}
    (hP : Controlled l y p d M P) (hz : z ∈ M) (hf : Full m {z} S)

local notation "V" => Finset.filter (fun e : Draw.Marked => Register.size (Sigma.fst e) = 1) (Draw.choices m H S (Singleton.singleton z))
local notation "L" => (fun _ : Site => rule hc 0)
local notation "f" => scattered g η (zone m t) pad P L l.edge l.small l.lattice d U M (Singleton.singleton z)
local notation "v" => Precision.Circuit.value g η (zone m t) pad P L l.edge l.small l.lattice d U M x
  (fun Y => Law.array (fun _ : ↥Y => p)) q (Singleton.singleton z)

include hz hP in
theorem edit (c : ↥({z} : Finset Site) → A) :
    form g l η (zone m t) pad P L d U (Free.packet H) (none_output m {z}) univ c =
      Free.edit g l y p d z pad (c ⟨z,mem_singleton_self _⟩) := by
  rw [change]
  have he (w : Word A m) :
      (P z w).mass (c ⟨z,mem_singleton_self _⟩) -
        (rule hc 0 w).mass (c ⟨z,mem_singleton_self _⟩) =
      y.edit.change p (inputs l h m d z) w (c ⟨z,mem_singleton_self _⟩) := by
    rw [hP z hz,add_sub_cancel_left]
  simp only [he]
  rfl

include hz hP hf in
set_option maxHeartbeats 1200000 in
theorem settle (c : ↥({z} : Finset Site) → A) :
    (∑ e ∈ V, Draw.price e.1 • f e c) - (∑ e ∈ V, Draw.price e.1 • v e c) =
      (∑ i : Grid m, applied g l η z i d U pad (rule hc 0)
        (child_free (zone m t) {z} (child z i)) (child_cover _ _ _) (c ⟨z,mem_singleton_self _⟩)) +
      Free.edit g l y p d z pad (c ⟨z,mem_singleton_self _⟩) := by
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  have ht := collect g hf (fun e => f e c - v e c) _
    (fun i w => split g l η (zone m t) pad P L d U M x q
      (fun Y => Law.array (fun _ : ↥Y => p)) hz i w c)
  rw [ht,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true,edit g l y p d z pad hP hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end
