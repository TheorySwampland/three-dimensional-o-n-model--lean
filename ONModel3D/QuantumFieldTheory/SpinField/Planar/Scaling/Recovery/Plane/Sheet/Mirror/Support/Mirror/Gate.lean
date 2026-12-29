module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Rotation

/-! Tangential reflection permutes the planar bits and transports
the rotation gate together with every untouched cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open StatisticalMechanics CenterPlane
open Stiffness.Markov (mirror mirror_apply mirror_symm reindex)
open Scaling.Equator.Plane (Bit place word)
open Scaling.Equator.Plane.Bridge (Row Config area hit hit_iff)
open UniqueCFT.Entropy

theorem mirror_other {j i : Fin 3} (hi : i ≠ j) (m : ℤ) (x : Site) :
    mirror j m x i = x i :=
  Function.update_of_ne hi _ _

theorem mirror_twice (j : Fin 3) (m : ℤ) (x : Site) : mirror j m (mirror j m x) = x := by
  simpa only [mirror_symm] using (mirror j m).symm_apply_apply x

theorem reflection_twice (j : Fin 3) (m : ℤ) (σ : Config) :
    reflection j m (reflection j m σ) = σ :=
  funext fun x => congrArg σ (mirror_twice j m x)

theorem reflection_commute {j : Fin 3} (hj : j ≠ 0) (m : ℤ) (σ : Config) :
    reflection 0 0 (reflection j m σ) = reflection j m (reflection 0 0 σ) := by
  funext x
  apply congrArg σ
  funext i
  by_cases hij : i = j
  · subst i
    rw [mirror_apply,mirror_other hj,mirror_other hj,mirror_apply]
  · rw [mirror_other hij]
    by_cases hi0 : i = 0
    · subst i
      rw [mirror_apply,mirror_apply,mirror_other hij]
    · rw [mirror_other hi0 0 x,mirror_other hi0 0 (mirror j m x),mirror_other hij m x]

def tangent (j : Fin 3) (m : ℤ) (x : Sweep.Site) : Sweep.Site :=
  fun k => if k.succ = j then 2*m-x k else x k

theorem tangent_twice (j : Fin 3) (m : ℤ) (x : Sweep.Site) :
    tangent j m (tangent j m x) = x := by
  funext k
  by_cases h : k.succ = j <;> simp [tangent,h]

def bitMirror (j : Fin 3) (m : ℤ) : Equiv.Perm Bit :=
  Function.Involutive.toPerm (f := fun i : Bit => (tangent j m i.1,i.2))
    (fun i => Prod.ext (tangent_twice j m i.1) rfl)

theorem bitMirror_twice (j : Fin 3) (m : ℤ) (i : Bit) :
    bitMirror j m (bitMirror j m i) = i := Prod.ext (tangent_twice j m i.1) rfl

private theorem place_succ (x : Sweep.Site) (k : Fin 2) : place x k.succ = x k := by
  fin_cases k <;> rfl

theorem place_bitMirror {j : Fin 3} (hj : j ≠ 0) (m : ℤ) (i : Bit) :
    place (bitMirror j m i).1 = mirror j m (place i.1) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · exact (mirror_other (Ne.symm hj) m (place i.1)).symm
  · rw [place_succ]
    change tangent j m i.1 l = mirror j m (place i.1) l.succ
    unfold tangent
    split
    · rename_i he
      rw [he,mirror_apply,← he,place_succ]
    · rename_i he
      rw [mirror_other he,place_succ]

def flip (j : Fin 3) (m : ℤ) (s : Finset Bit) : Finset Bit :=
  s.map (bitMirror j m).toEmbedding

theorem mem_flip {j : Fin 3} {m : ℤ} {s : Finset Bit} {i : Bit} :
    i ∈ flip j m s ↔ bitMirror j m i ∈ s := by
  rw [flip,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [show (bitMirror j m).toEmbedding x = bitMirror j m x from rfl,bitMirror_twice]
  · intro hi
    exact ⟨bitMirror j m i,hi,bitMirror_twice _ _ _⟩

theorem flip_twice (j : Fin 3) (m : ℤ) (s : Finset Bit) : flip j m (flip j m s) = s := by
  ext i
  rw [mem_flip,mem_flip,bitMirror_twice]

def index (j : Fin 3) (m : ℤ) (s : Finset Bit) : ↥s ≃ ↥(flip j m s) :=
  Finset.equivMap (bitMirror j m).toEmbedding s

def reflected (j : Fin 3) (m : ℤ) (s : Finset Bit) : Row s ≃ Row (flip j m s) :=
  Equiv.piCongrLeft' (fun _ : ↥s => Bool) (index j m s)

theorem reflected_apply (j : Fin 3) (m : ℤ) (s : Finset Bit) (x : Row s) (i : ↥s) :
    reflected j m s x (index j m s i) = x i := by
  change x ((index j m s).symm (index j m s i)) = x i
  rw [Equiv.symm_apply_apply]

theorem area_flip {j : Fin 3} (hj : j ≠ 0) (m : ℤ) (s : Finset Bit) :
    area (flip j m s) = (area s).map (mirror j m).toEmbedding := by
  ext u
  simp only [area,Finset.mem_image,flip,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨place a.1,⟨a,ha,rfl⟩,(place_bitMirror hj m a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨bitMirror j m a,⟨a,ha,rfl⟩,place_bitMirror hj m a⟩

theorem hit_reflected {j : Fin 3} (hj : j ≠ 0) (m : ℤ) {s : Finset Bit} (x : Row s)
    (σ : Config) : σ ∈ hit (reflected j m s x) ↔ reflection j m σ ∈ hit x := by
  have he (i : ↥s) : word σ (index j m s i) = word (reflection j m σ) i := by
    change word σ (bitMirror j m (i : Bit)) = _
    simp only [word]
    change Scaling.Equator.Plane.digit i.val.2 (σ (place (bitMirror j m (i : Bit)).1)) = _
    rw [place_bitMirror hj]
    rfl
  rw [hit_iff,hit_iff]
  constructor
  · intro h i
    simpa only [he,reflected_apply] using h (index j m s i)
  · intro h i
    obtain ⟨k,rfl⟩ := (index j m s).surjective i
    simpa only [he,reflected_apply] using h k

theorem mem_mirror_map (j : Fin 3) (m : ℤ) (D : Finset Site) (p : Site) :
    mirror j m p ∈ D.map (mirror j m).toEmbedding ↔ p ∈ D := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨u,hu,he⟩
    exact (show u = p from (mirror j m).injective he) ▸ hu
  · exact fun hp => ⟨p,hp,rfl⟩

theorem reflection_turn (j : Fin 3) (m : ℤ) (D : Finset Site) (g : Site → Rot 2) (σ : Config) :
    reflection j m (turn (D.map (mirror j m).toEmbedding) (fun u => g (mirror j m u)) σ) =
      turn D g (reflection j m σ) := by
  funext p
  change turn (D.map (mirror j m).toEmbedding) (fun u => g (mirror j m u)) σ (mirror j m p) =
    turn D g (reflection j m σ) p
  simp only [turn,mem_mirror_map,mirror_twice]
  rfl

def reflectGate {j : Fin 3} (hj : j ≠ 0) (m : ℤ) {s : Finset Bit} {x y : Row s}
    (B : Gate x y) : Gate (reflected j m s x) (reflected j m s y) where
  rot := fun u => B.rot (mirror j m u)
  sends := by
    intro t ht z σ
    have hT : ∃ t₀ : Finset Bit, t = flip j m t₀ := ⟨flip j m t,(flip_twice j m t).symm⟩
    obtain ⟨t₀,rfl⟩ := hT
    have ht₀ : Disjoint s t₀ := by
      refine Finset.disjoint_left.mpr fun i hi ht' => ?_
      exact Finset.disjoint_left.mp ht
        (Finset.mem_map_of_mem (bitMirror j m).toEmbedding hi)
        (Finset.mem_map_of_mem (bitMirror j m).toEmbedding ht')
    obtain ⟨w,rfl⟩ := (reflected j m t₀).surjective z
    simp only [Set.mem_inter_iff,hit_reflected hj,area_flip hj,reflection_turn]
    exact B.sends ht₀ w (reflection j m σ)

theorem separated_upper {j : Fin 3} (hj : j ≠ 0) (m : ℤ) (s : Finset Bit)
    (h : ∀ u ∈ area s, m+1 ≤ u j) :
    Disjoint (neighborhood (area s)) (area (flip j m s)) := by
  rw [area_flip hj]
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,hu,hn⟩ := neighborhood_near hx
  have h₁ := h u hu
  have h₂ := (abs_le.mp (hn j)).1
  obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hy
  have h₃ := h v hv
  have h₄ : x j = 2*m-v j := by
    rw [← he]
    exact mirror_apply j m v
  omega

theorem separated_lower {j : Fin 3} (hj : j ≠ 0) (m : ℤ) (s : Finset Bit)
    (h : ∀ u ∈ area s, u j ≤ m-1) :
    Disjoint (neighborhood (area s)) (area (flip j m s)) := by
  rw [area_flip hj]
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,hu,hn⟩ := neighborhood_near hx
  have h₁ := h u hu
  have h₂ := (abs_le.mp (hn j)).2
  obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hy
  have h₃ := h v hv
  have h₄ : x j = 2*m-v j := by
    rw [← he]
    exact mirror_apply j m v
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
