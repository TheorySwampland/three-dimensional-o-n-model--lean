module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Mirror.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask

/-! The reflected plane gate has the actual reflected bond weights.
This gives the reflection relation for the masked matrix entry. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure
open CenterPlane
open Stiffness.Markov (mirror mirror_apply)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config area hit sideFactor flip_eq)
open NonGaussian (betaChi)
open scoped InnerProductSpace ComplexConjugate

private theorem mirror_step {j i : Fin 3} (hi : i ≠ j) (m : ℤ) (x : Site) :
    mirror j m (x + Pi.single i 1) = mirror j m x + Pi.single i 1 := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [mirror_apply,Ne.symm hi]
  · simp [mirror_other hk]

private theorem mirror_reverse (j : Fin 3) (m : ℤ) (x : Site) :
    mirror j m (x + Pi.single j 1) + Pi.single j 1 = mirror j m x := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [mirror_apply]
    omega
  · simp [mirror_other hk,hk]

private def bondMirror (j : Fin 3) (m : ℤ) (e : LatticeBond) : LatticeBond :=
  (mirror j m (if e.2 = j then target e else e.1),e.2)

private theorem bondMirror_target (j : Fin 3) (m : ℤ) (e : LatticeBond) :
    target (bondMirror j m e) = mirror j m (if e.2 = j then e.1 else target e) := by
  by_cases h : e.2 = j
  · simpa only [bondMirror,target,h,ite_true] using mirror_reverse j m e.1
  · simpa only [bondMirror,target,ite_eq_right h] using (mirror_step h m e.1).symm

private theorem bondMirror_twice (j : Fin 3) (m : ℤ) (e : LatticeBond) :
    bondMirror j m (bondMirror j m e) = e := by
  refine Prod.ext ?_ rfl
  change mirror j m (if e.2 = j then target (bondMirror j m e) else (bondMirror j m e).1) = e.1
  by_cases h : e.2 = j
  · rw [ite_eq_left h,bondMirror_target,ite_eq_left h,mirror_twice]
  · change mirror j m (if e.2 = j then target (bondMirror j m e)
      else mirror j m (if e.2 = j then target e else e.1)) = e.1
    rw [ite_eq_right h,ite_eq_right h,mirror_twice]

private def bondPerm (j : Fin 3) (m : ℤ) : Equiv.Perm LatticeBond :=
  Function.Involutive.toPerm (f := bondMirror j m) (bondMirror_twice j m)

private theorem flatBonds_mirror (j : Fin 3) (m : ℤ) (D : Finset Site) :
    (flatBonds 0 D).map (bondPerm j m).toEmbedding =
      flatBonds 0 (D.map (mirror j m).toEmbedding) := by
  ext b
  obtain ⟨e,rfl⟩ := (bondPerm j m).surjective b
  have he : bondPerm j m e ∈ (flatBonds 0 D).map (bondPerm j m).toEmbedding ↔
      e ∈ flatBonds 0 D := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,h⟩
      exact ((bondPerm j m).injective h) ▸ hu
    · exact fun h => ⟨e,h,rfl⟩
  rw [he]
  simp only [flatBonds,Finset.mem_filter,mem_incident]
  change (e.1 ∈ D ∨ target e ∈ D) ∧ e.2 ≠ 0 ↔
    ((bondMirror j m e).1 ∈ D.map (mirror j m).toEmbedding ∨
      target (bondMirror j m e) ∈ D.map (mirror j m).toEmbedding) ∧ e.2 ≠ 0
  rw [bondMirror_target]
  change _ ↔ (mirror j m (if e.2 = j then target e else e.1) ∈ D.map (mirror j m).toEmbedding ∨
    mirror j m (if e.2 = j then e.1 else target e) ∈ D.map (mirror j m).toEmbedding) ∧ e.2 ≠ 0
  rw [mem_mirror_map,mem_mirror_map]
  by_cases h : e.2 = j
  · rw [ite_eq_left h,ite_eq_left h,or_comm]
  · rw [ite_eq_right h,ite_eq_right h]

private theorem bond_value_mirror (j : Fin 3) (m : ℤ) (e : LatticeBond) (σ : Config) :
    bondValue 2 (bondPerm j m e) σ = bondValue 2 e (reflection j m σ) := by
  rw [bondValue_apply,bondValue_apply]
  change ⟪(σ (bondMirror j m e).1).val,(σ (target (bondMirror j m e))).val⟫_ℝ =
    ⟪(σ (mirror j m e.1)).val,(σ (mirror j m (target e))).val⟫_ℝ
  rw [bondMirror_target]
  by_cases h : e.2 = j
  · simpa only [bondMirror,h,ite_true] using
      (real_inner_comm (σ (mirror j m e.1)).val (σ (mirror j m (target e))).val)
  · simp only [bondMirror,h,ite_false]

private theorem energy_mirror (j : Fin 3) (m : ℤ) (D : Finset Site) (σ : Config) :
    energy 2 (flatBonds 0 (D.map (mirror j m).toEmbedding)) σ =
      energy 2 (flatBonds 0 D) (reflection j m σ) := by
  rw [energy_apply,energy_apply,← flatBonds_mirror,Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ => bond_value_mirror j m e σ

private theorem front_mirror {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (D : Finset Site) (g : Site → Rot 2) (σ : Config) :
    front betaChi 0 (D.map (mirror j m).toEmbedding) (fun u => g (mirror j m u)) σ =
      front betaChi 0 D g (reflection j m σ) := by
  rw [front_apply,front_apply,Finset.prod_map]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [normalWeight_apply,normalWeight_apply]
  have he₀ : reflection j m σ u = σ (mirror j m u) := rfl
  have he₁ : reflection j m σ (u + Pi.single 0 1) = σ (mirror j m u + Pi.single 0 1) :=
    congrArg σ (mirror_step hj.symm m u)
  simp only [Equiv.toEmbedding_apply,mirror_twice,he₀,he₁]

theorem factor_reflectGate {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (σ : Config) :
    (reflectGate hj m B).factor σ = B.factor (reflection j m σ) := by
  change sideFactor (flip j m s) (fun u => B.rot (mirror j m u)) σ =
    sideFactor s B.rot (reflection j m σ)
  rw [sideFactor,sideFactor,area_flip hj,flatWeight_apply,flatWeight_apply,
    energy_mirror,energy_mirror,reflection_turn,front_mirror hj]
  have h (τ : Config) : CenterPlane.flip 0 τ = reflection 0 0 τ := (flip_eq τ).symm
  rw [h,h,reflection_commute hj]

theorem value_reflectGate {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (σ : Config) :
    Block.value (reflectGate hj m B) σ = conj (Block.value B (reflection j m σ)) := by
  unfold Block.value
  have he := hit_reflected hj m x σ
  by_cases hs : σ ∈ hit (reflected j m s x)
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (he.mp hs),factor_reflectGate,
      reflection_commute hj,Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem (mt he.mpr hs),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
