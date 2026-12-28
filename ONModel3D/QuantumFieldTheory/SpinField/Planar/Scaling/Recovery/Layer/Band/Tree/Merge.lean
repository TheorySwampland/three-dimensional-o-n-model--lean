module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group

/-! Two successive independent updates have a single private rule
on a larger block. The input letters remain available as the history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A H B : Type} [Fintype H] {c : Site} {L m r : ℕ}

theorem child_child (i : Site) (d : ↥(box m)) (e : ↥(box r)) :
    child r (child m i d) e = child (combine m r) i (grid m r (d,e)) := by
  change width r • (width m • i + d.val) + e.val =
    width (combine m r) • i + (width r • d.val + e.val)
  rw [width_combine,mul_smul,smul_add,add_assoc]

theorem nested_mass (Q : Sensor H c L) (σ : Ω) (i : Site) (w : Word H (combine m r)) :
    ((grouped (grouped Q r) m).read σ i).mass (group H m r w) =
      ((grouped Q (combine m r)).read σ i).mass w := by
  have he := Fintype.prod_equiv (grid m r)
    (fun p => (Q.read σ (child r (child m i p.1) p.2)).mass (w (grid m r p)))
    (fun j => (Q.read σ (child (combine m r) i j)).mass (w j))
    (fun p => by rw [child_child])
  rw [Fintype.prod_prod_type] at he
  exact he

variable [Fintype A] [Fintype B] (K : Site → Word H r → Law A) (T : Site → Word A m → Law B)

def merge (i : Site) (w : Word H (combine m r)) : Law B :=
  (Law.array fun d => K (child m i d) (group H m r w d)).bind (T i)

theorem merge_read (Q : Sensor H c L) (σ : Ω) (i : Site) :
    (one Q (combine m r) (merge K T)).output.read σ i =
      (one (one Q r K).output m T).output.read σ i := by
  let v (d : ↥(box m)) := (grouped Q r).read σ (child m i d)
  let D (d : ↥(box m)) := K (child m i d)
  change _ = (Law.array (fun d => (v d).bind (D d))).bind (T i)
  rw [← Law.array_bind v D,Law.bind_assoc]
  ext b
  refine Fintype.sum_equiv (group H m r) _ _ fun w => ?_
  exact congrArg (· * (merge K T i w).mass b) (nested_mass Q σ i w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
