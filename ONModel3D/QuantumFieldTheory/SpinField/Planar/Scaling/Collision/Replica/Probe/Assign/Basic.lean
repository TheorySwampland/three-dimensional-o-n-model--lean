module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion

/-! Choose a layer independently for each occurrence of a site. Two
equal sites still have separate indices and independent choices. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

variable {I : Type}

def assign (p : List I) (σ : Fin p.length → Bool) : List (Bool × I) :=
  List.ofFn fun i => (σ i, p.get i)

@[simp] theorem assign_snd (p : List I) (σ : Fin p.length → Bool) :
    (assign p σ).map Prod.snd = p := by
  rw [assign, List.map_ofFn]
  exact List.ofFn_get p

@[simp] theorem assign_length (p : List I) (σ : Fin p.length → Bool) :
    (assign p σ).length = p.length := List.length_ofFn

theorem mem_assign {p : List I} {σ : Fin p.length → Bool} {x : Bool × I}
    (hx : x ∈ assign p σ) : x.2 ∈ p :=
  assign_snd p σ ▸ List.mem_map_of_mem (f := Prod.snd) hx

theorem assign_map {J : Type} (f : I → J) (p : List I) (σ : Fin p.length → Bool) :
    (assign p σ).map (fun i => f i.2) = p.map f := by
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map f) (assign_snd p σ)

@[simp] theorem load_assign (a b : I → ℝ) (p n : List I)
    (σ : Fin p.length → Bool) (τ : Fin n.length → Bool) :
    load a b (assign p σ) (assign n τ) = (p.map a).prod * (n.map b).prod := by
  rw [load, assign_map, assign_map]

theorem prod_assign (s : Sample I) (p : List I) :
    ((p.map (Prod.mk true)).map (folded s)).prod =
      ∑ σ, ((assign p σ).map (spin s)).prod := by
  conv_lhs => rw [← List.ofFn_get p]
  simp only [assign, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin p.length => Bool) (fun i b => spin s (b, p.get i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
