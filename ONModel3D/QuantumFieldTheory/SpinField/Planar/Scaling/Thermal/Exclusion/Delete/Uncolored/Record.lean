module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Comparison

/-! An arbitrary nonnegative continuous observation of the folded
spins, multiplied by the true two-colour likelihood, is a transverse
record after a single global reflection average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open Single (Layout Grouping Front contacts mem_contacts grouping Absent read)
open XY.Current (internalBonds mem_internal)
open Arm.Uncolored (reflect flip even)
variable {A Ω : Finset Site} {w : BondState A} {i : Fin 2} {q : Site → Site} {z : Site}
open Single (test display likelihood)
open Stress.Fixed.Construction.WallGate (region mem_region PinBound)
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open Arm.Uncolored (IsRecord)
open LayerBridge.Twist (graphWeight Separates)
variable {F : SpinConfiguration 2 → ℝ} {J L : LatticeBond → ℝ}

theorem fold_depends (hd : DependsOn F (A : Set Site)) (w : BondState A) (i : Fin 2) :
    DependsOn (F ∘ fold w i) (A : Set Site) := by
  intro σ τ h
  apply hd
  intro x hx
  have hu (j : Fin 2) : (fold w i σ x).val j = (fold w i τ x).val j := by
    rw [fold_coord,fold_coord,h x hx]
  exact Subtype.ext (PiLp.ext hu)

theorem folded_test (w : BondState A) (i : Fin 2) (a : ↥Ω → Circle)
    (J : LatticeBond → ℝ) (F : SpinConfiguration 2 → ℝ) :
    test J w (i,false) (edge A) (free w i) (F ∘ fold w i) a =
      likelihood J w (read i a) * F (fold w i (read i a)) := by
  rw [test,Single.portion,ite_eq_left (absent w i _)]
  rfl

theorem record (g : Grouping w i (edge A) (free w i) q z) (ha : A ⊆ Ω)
    (hJ : 0 ≤ J) (hl : ∀ f ∈ internalBonds A, L f = J f)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (A : Set Site)) :
    IsRecord (region Ω A) (region Ω (edge A)) (start Ω) (stop Ω) (fun f => L f.val)
      (g.lift ha) (even (test J w (i,false) (edge A) (free w i) (F ∘ fold w i))) := by
  have hg := layout w i
  let G := F ∘ fold w i
  let H := test (Λ := Ω) J w (i,false) (edge A) (free w i) G
  have hc : Continuous H := Single.continuous_test hJ hg.disjoint (hf.comp (continuous_fold w i)) _ _
  have hn (a : ↥Ω → Circle) : 0 ≤ H a :=
    mul_nonneg (Single.portion_nonneg hJ _ _ _ _ _) (hp _)
  have hu (a b : ↥Ω → Circle) (he : ∀ x ∈ region Ω A, a x = b x) : H a = H b := by
    have hh : ∀ x ∈ A, read i a x = read i b x :=
      fun x hx => Single.read_eq _ _ ⟨x,ha hx⟩ _ (he _ (mem_region.mpr hx))
    unfold H G
    rw [folded_test,folded_test,Single.likelihood_depends J w hh]
    exact congrArg (_ * ·) (fold_depends hd w i hh)
  refine ⟨fun x _ => mem_region.mpr (g.maps _),fun a => add_nonneg (hn a) (hn a⁻¹),
    hc.add (hc.comp continuous_inv), ?_, g.compatible hg ha, ?_⟩
  · intro a b he
    exact congrArg₂ (· + ·) (hu a b he) (hu a⁻¹ b⁻¹ fun x hx => congrArg Inv.inv (he x hx))
  · intro a r
    have he : even (display w (i,false) (edge A) (free w i) G)
        (flip (g.lift ha) r a) = even (display w (i,false) (edge A) (free w i) G) a := by
      have hT : display (Λ := Ω) w (i,false) (edge A) (free w i) G =
          fun b => F (fold w i (read i b)) :=
        funext fun _ => ite_eq_left (absent w i _)
      rw [hT]
      exact stable g ha hd a r
    rw [Single.even_test ha, Single.even_test ha, he, mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (g.cancel_angle hg ha hl a r)


theorem average_le {C : ℝ} {T : Finset Site} (ha : A ⊆ Ω) (hne : A.Nonempty)
    (hJ : 0 ≤ J) (hl : ∀ f ∈ internalBonds A, L f = J f)
    (hs : Separates (start Ω) (stop Ω) (fun f => J f.val) (fun f => L f.val)
      (region Ω A) (region Ω T)ᶜ (region Ω T))
    (hc : 0 ≤ C) (hpin : PinBound (Single.field Ω L) (region Ω A) (region Ω T) C)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (A : Set Site))
    (w : BondState A) (i : Fin 2) :
    let G (σ : SpinConfiguration 2) := likelihood J w σ * F (fold w i σ)
    Single.mean Ω L G ≤ C ^ 2 * Single.mean Ω J G := by
  intro G
  obtain ⟨q,z,hq⟩ := grouping (V := free w i) hne (edge_subset A) w i
  let H := test (Λ := Ω) J w (i,false) (edge A) (free w i) (F ∘ fold w i)
  have ht : Continuous H := Single.continuous_test hJ (layout w i).disjoint
    (hf.comp (continuous_fold w i)) _ _
  have hu : LayerBridge.Twist.average (Single.field Ω L) (even H) ≤
      C ^ 2 * LayerBridge.Twist.average (Single.field Ω J) (even H) :=
    (record hq ha hJ hl hf hp hd).average_le ((front _ _).graph L) hs hc hpin
  rw [Single.even_average L ht,Single.even_average J ht,mul_left_comm (C ^ 2)] at hu
  have he : H = fun a => G (read i a) := funext fun a => folded_test _ _ _ _ _
  rw [he] at hu
  unfold Single.mean Single.field
  rw [← Single.read_average (Λ := Ω) (fun f => L f.val) i G,
    ← Single.read_average (Λ := Ω) (fun f => J f.val) i G]
  exact le_of_mul_le_mul_left hu zero_lt_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
