module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Exchange

/-! Retain the newly registered components that meet the occupied
parents. The separated complement has the ordinary coarse activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
variable {I J X A : Type} [CommSemiring A]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)} {P : Finset X}
    (r : Registration G S H T J)

theorem placement (W : J → A) {D : Finset J} (hd : D ⊆ r.domain)
    (hs : ∀ i ∈ r.domain, H.Apart P (r.site i) → i ∈ D) :
    (lift G r.label).partition W D =
      ∑ V ∈ D.powerset with Attached (adjacent H D r.site) (close H D r.site P) V,
        compatibleProduct (lift G r.label) W V *
          (blocks H).partition (r.result W) (away H T (P ∪ V.biUnion r.site)) := by
  have he : ∀ i ∈ D, ∀ j ∈ D, (lift G r.label).clash i j → j ∈ adjacent H D r.site i :=
    fun i hi j hj h => mem_filter.mpr ⟨hj,r.place.contact i (hd hi) j (hd hj) h⟩
  rw [Spherical.Pressure.Fusion.partition,Joining.Precision.Partition.regroup
    (adjacent H D r.site) (close H D r.site P)]
  refine sum_congr rfl fun V hv => ?_
  rw [← remote_partition,← free_eq r hd hs,Spherical.Pressure.Fusion.partition,mul_sum]
  exact sum_congr rfl fun U hu => Spherical.Pressure.Fusion.union W
    (free_apart he (mem_powerset.mp (mem_filter.mp hv).1) (mem_powerset.mp hu))

theorem registered (W : J → A) {D : Finset I}
    (hs : ∀ i ∈ r.domain, H.Apart P (r.site i) → r.label i ∈ D) :
    let E := Translation.Vacuum.over r.domain r.label D
    G.partition (r.original W) D =
      ∑ V ∈ E.powerset with Attached (adjacent H E r.site) (close H E r.site P) V,
        compatibleProduct (lift G r.label) W V *
          (blocks H).partition (r.result W) (away H T (P ∪ V.biUnion r.site)) := by
  exact ((projects G r.label r.domain).fold_over W D).symm.trans
    (placement r W (filter_subset _ _) (fun i hi h => mem_filter.mpr ⟨hi,hs i hi h⟩))

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem exchange (W : J → B) {D : Finset I} {V : I → B} {φ : B →ₗ[ℂ] ℂ}
    (hx : Exchange G D V (r.original W) φ)
    (hs : ∀ i ∈ r.domain, H.Apart P (r.site i) → r.label i ∈ D) :
    let E := Translation.Vacuum.over r.domain r.label D
    φ (G.partition V D) =
      ∑ U ∈ E.powerset with Attached (adjacent H E r.site) (close H E r.site P) U,
        φ (compatibleProduct (lift G r.label) W U *
          (blocks H).partition (r.result W) (away H T (P ∪ U.biUnion r.site))) := by
  dsimp only
  rw [commute hx.family,registered r W hs,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
