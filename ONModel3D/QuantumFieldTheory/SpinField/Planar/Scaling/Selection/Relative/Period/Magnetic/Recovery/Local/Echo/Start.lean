module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Start


/-! The projected magnetic representative and the common vacuum insertion give the actual initial pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

variable (hqu : q ≤ u) (hq : q < 1/2)
    (T : Layout F u q k) (h : Margin F q v u s a)
    (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q))

local notation "J" => Joint F q u n


open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Flow.Slot (Room)

theorem join_blank (O : Family) : Flow.join O Placement.empty = O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
  change Fin.append O.2 (Fin.elim0 : Fin 0 → Item) (Fin.castAdd 0 j) = _
  exact Fin.append_left _ _ _

include p p' r in
theorem blank (hc : Seed.Clearance h.blank.window) (hv : Recognizes P₀ D V) :
    Atom v P P₁ D (Initial.Place.blank F q) (h.total η hA hq V) := by
  refine ⟨fun i => Fin.elim0 i,fun O ho hp => ?_⟩
  have he := (Word.integrate p p' r hA hq Fin.elim0 ho h.blank.window hv h.positive hp
    (fun i => Fin.elim0 i) hc rfl).2
  have he' : pair (P₁ O) (h.total η hA hq V) = ∫ y in cube v, D.density O y := by
    have hh : (fun i : Fin 0 => Power.pure (n := n) 1 (point η
        (Fin.elim0 i : Flow.Slot.Local F q))) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hh,show Word.output Fin.elim0 h.blank.window = Placement.empty from rfl,join_blank] at he
    exact he
  change Tendsto (D.cost P (Flow.join O Placement.empty) 0 _) _ _
  rw [join_blank,he']
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [r.away (Mark.plain_interior r.fit ho.valid.1 hp)
    (away_exterior hA ho hp h.positive_outer h.outer)] with t ht
  rw [Data.cost,Data.subtraction,zero_smul,map_zero,sub_zero,
    setIntegral_congr_fun (show MeasurableSet (cube v) from measurableSet_ball) ht.2]

variable {A : Type} [Fintype A] {γ : ℝ}
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (Y : Fin 2 → Values n (Mass F u)) (Z : Values n (Mass F u))
    (c Δ : ℝ)

theorem start (hz : Atom v P P₁ D (Initial.Place.blank F q) Z)
    (hy : ∀ i, Contact.Reads F v P P₁ D i (Color.project Y i)) (w : A × Tag.Bits) :
    (Local.Start.initial h₀ b₀ c Δ w,letter (Color.initial c Δ Z Y) w) ∈ space v P P₁ D η := by
  have hi (i : Fin 2) : Atom v P P₁ D (h₀.centerLeg b₀ i) (Color.project Y i) :=
    ⟨fun _ => rfl,hy i⟩
  have he : (Local.Start.initial h₀ b₀ c Δ w,letter (Color.initial c Δ Z Y) w) =
      (Local.Start.count A)⁻¹ • ((point η (Initial.Place.blank F q),Z) +
        c • ∑ i, Tag.mark i w • F.ends.unit.val^(-Δ) •
          (point η (h₀.centerLeg b₀ i),Color.project Y i)) := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.fst_add,Prod.fst_sum]
      rfl
    funext j
    simp only [Prod.smul_snd,Prod.snd_add,Prod.snd_sum,Pi.smul_apply,Pi.add_apply,
      Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (generated hz)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (generated (hi i))))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
