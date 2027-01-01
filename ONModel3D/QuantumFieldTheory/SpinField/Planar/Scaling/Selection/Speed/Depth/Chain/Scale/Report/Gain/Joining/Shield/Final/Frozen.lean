module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Exterior

/-! At any activated packet the scalar inverse acts separately on the attached observable and the remote component. Only the attached part sees deleted prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (markedAt mask)

theorem split_inside (h : V ⊆ pieces (lattice H) Z) : support V ⊆ Z := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact mem_powerset.mp (mem_filter.mp (h hX)).1 hx

theorem split_apart (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H V) (ht : Acceleration.Register.Packet H T)
    (ha : (lattice H).Apart (output m V) (output m T)) :
    (lattice H).Apart (support V) (support T) := by
  apply (apart_iff g.positive.le).mpr
  intro x hx y hy
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hy
  exact Acceleration.Register.distinct g hv ht ha hX hY hx hy

variable {l : Finset Site → E} {r₀ : Finset Site → F}
    {z b : Reading} (J : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)

def active (H : ℝ) (D : Finset (Finset Site)) (l : Finset Site → E) (P : Finset Site) :=
  if Translation.Reversal.split H P ⊆ D then l P else 0

theorem frozen (hH : 0 ≤ H) (hd : (lattice H).Apart (support V) (support T))
    (hr : Regular t (gas H z) (support V ∪ support T))
    (hs : ∀ Q ⊆ support T, Translation.Reversal.split H Q ⊆ D)
    (he : ∀ P ⊆ support V, ∀ Q ⊆ support T, Translation.Reversal.split H P ⊆ D →
      table H b (P ∪ Q) = J (l P) (r₀ Q)) :
    markedAt H t z D b (V ∪ T) =
      J (divide t (gas H z) (active H D l) (support V))
        (divide t (gas H z) r₀ (support T)) := by
  have hu : support (V ∪ T) = support V ∪ support T := by ext; simp [support,or_and_right,exists_or]
  rw [markedAt,normalizedPacket,hu]
  refine divide_union J (disjoint hd) (multiplicative hH hd z) hr ?_
  intro P hp Q hq
  have hq' := hs Q hq
  have hm : Translation.Reversal.split H (P ∪ Q) ⊆ D ↔ Translation.Reversal.split H P ⊆ D := by
    rw [split_union hH (hd.restrict hp hq)]
    exact ⟨fun h => subset_union_left.trans h,fun h => union_subset h hq'⟩
  rw [table,mask,active]
  by_cases hu : Translation.Reversal.split H P ⊆ D
  · rw [ite_eq_left (hm.mpr hu),ite_eq_left hu]
    exact he P hp Q hq hu
  rw [ite_eq_right (mt hm.mp hu),ite_eq_right hu,map_zero,LinearMap.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
