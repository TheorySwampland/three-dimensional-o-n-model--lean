module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Restrict

/-! Restrict a specified group of first-sheet legs to a finite volume.
Packing commutes with restriction, including for repeated sites. All
access bounds remain valid before the volume contains every leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open Filter NonGaussian Bridge
open Free (Dose Legs)

def trim (Λ : Finset Site) (X : List Site) : List ↥Λ :=
  X.filterMap fun x => if h : x ∈ Λ then some ⟨x,h⟩ else none

theorem trim_pack (Λ : Finset Site) (X : List Site) :
    Free.trim Λ (pack X) = pack (trim Λ X) := by
  rw [Free.trim,pack,trim,pack,List.filterMap_map,List.map_filterMap]
  refine congrArg (fun f => X.filterMap f) (funext fun x => ?_)
  by_cases h : x ∈ Λ <;> simp [h]

theorem trim_join (Λ : Finset Site) (P : Legs) (X : List Site) :
    Free.trim Λ (P ++ pack X) = Free.trim Λ P ++ pack (trim Λ X) := by
  rw [← trim_pack,Free.trim,List.filterMap_append]
  rfl

theorem trim_length_le (Λ : Finset Site) (X : List Site) :
    (trim Λ X).length ≤ X.length := List.length_filterMap_le _ _

variable {Λ : Finset Site} {X Y : List Site}

theorem trim_mem {x : ↥Λ} (hx : x ∈ trim Λ X) : x.val ∈ X := by
  obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp hx
  split at he
  · cases Option.some.inj he
    exact hy
  · contradiction

theorem inside_pack (hx : ∀ x ∈ X, x ∈ Λ) : Free.Inside Λ (pack X) := by
  intro y hy
  obtain ⟨x,hi,rfl⟩ := List.mem_map.mp hy
  exact hx x hi

theorem trim_length (hx : ∀ x ∈ X, x ∈ Λ) : (trim Λ X).length = X.length := by
  have h := (inside_pack hx).trim_length
  rw [trim_pack] at h
  simpa only [pack,List.length_map] using h

theorem trim_eventually (X : List Site) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ X, x ∈ Λ := by
  filter_upwards [eventually_ge_atTop X.toFinset] with Λ h x hx
  exact h (List.mem_toFinset.mpr hx)

theorem trim_length_eventually (X : List Site) :
    ∀ᶠ Λ : Finset Site in atTop, (trim Λ X).length = X.length :=
  (trim_eventually X).mono fun _ h => trim_length h

variable {ν : State} {v : Dose} {a b : Site → ℝ} {S : Site → Site → Prop}
    {d : ℕ} {r A B : ℝ} {P N : Legs}

theorem Access.restrict (ha : Access (Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site) :
    Access (response (Free.graph Λ) 1) |Free.field Λ v| (fun x => a x.val) (fun x => b x.val)
      (fun x y => S x.val y.val) d r A B (Free.trim Λ P) (Free.trim Λ N) (trim Λ X) (trim Λ Y) where
  hr := ha.hr
  hA := ha.hA
  hB := ha.hB
  lenP := (Nat.add_le_add (Free.trim_length Λ P) (trim_length_le Λ X)).trans ha.lenP
  lenN := (Nat.add_le_add (Free.trim_length Λ N) (trim_length_le Λ Y)).trans ha.lenN
  allowed := by
    have h := Free.allowed_restrict (v := |v|) ha.allowed Λ
    rw [trim_join,trim_join,Free.field_abs] at h
    exact h
  plus x hx := ha.plus _ (trim_mem hx)
  minus x hx := ha.minus _ (trim_mem hx)
  leg i hi hl j hj := (Free.response_le_edge hν i.2 j).trans
    (ha.leg _ (Free.trim_mem hi) hl _ (trim_mem hj))
  field i hi j hj := (Free.response_le_edge hν i j).trans
    (ha.field i.val hi _ (trim_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
end
