module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Transfer

/-! Split a corner sum into one term at each cell, using the
induced order on each rectangle. Each term uses the letters and
spins of a window centered on that cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] {L R d ℓ t u n b : ℕ} {i : Site} {T : Finset Site}

/-- The complete contribution of a site to a finite sum of corners. -/
def cornerMass (P : Sensor A 0 L) (u t d ℓ : ℕ) (i : Site) (x : Word A R) (σ : Ω) : ℝ :=
  cornerSum d ℓ fun B => increment P (Carrier.extend x) (B ∩ future R u t i) i σ

theorem cornerMass_sum (P : Sensor A 0 L) (u t : ℕ) (hR : d + ℓ ≤ R)
    (x : Word A R) (σ : Ω) :
    (∑ i ∈ box R, cornerMass P u t d ℓ i x σ) =
      ∑ v ∈ box d, cut P (Carrier.extend x) v (v + fun _ => (ℓ:ℤ)) σ := by
  unfold cornerMass cornerSum cut corners
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum]
  exact congrArg (sign g * ·) (sum_increment_full u t (fun T => load P (Carrier.extend x) T σ)
    (load_empty ..) ((cornerBox_window v ℓ g).trans (window_box hv hR)))

theorem cornerMass_measurable (P : Sensor A 0 L) (u t d ℓ : ℕ) (i : Site) (x : Word A R) :
    Measurable (cornerMass P u t d ℓ i x) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul ((measurable_load P _ _).sub (measurable_load P _ _))

omit [Nonempty A] in
theorem increment_near (P : Sensor A 0 L) (hT : T ⊆ move i (box ℓ))
    {x y : Site → A} {σ τ : Ω} (hx : ∀ j ∈ move i (box (ℓ+1)), x j = y j)
    (hσ : ∀ w, index 0 L w ∈ move i (box (ℓ+1)) → σ w = τ w) :
    increment P x T i σ = increment P y T i τ := by
  have he {S : Finset Site} (hS : S ⊆ T) : load P x S σ = load P y S τ :=
    (load_letters P (T := S) (fun j hj => hx j (window_mono i (Nat.le_succ _) (hT (hS hj)))) σ).trans
      (load_depends P y S fun w hw => hσ w (around_window (hS.trans hT) hw))
  exact congrArg₂ (· - ·) (he le_rfl) (he (erase_subset ..))

theorem cornerMass_local (P : Sensor A 0 L) (u t d ℓ : ℕ) (i : Site) :
    LocalRead (R := R) L (ℓ+1) i (cornerMass P u t d ℓ i) := by
  intro x y σ τ hx hσ
  refine sum_congr rfl fun v _ => sum_congr rfl fun g _ => congrArg (sign g * ·) ?_
  by_cases hi : i ∈ cornerBox ℓ v g
  · exact increment_near P (inter_subset_left.trans (cornerBox_near hi)) hx hσ
  have hm : i ∉ cornerBox ℓ v g ∩ future R u t i := fun h => hi (mem_inter.mp h).1
  exact (increment_notMem P _ hm _).trans (increment_notMem P _ hm _).symm

omit [Fintype A] in
theorem LocalRead.mono {F : Word A R → Ω → ℝ} (hf : LocalRead L t i F)
    (ht : t ≤ b) : LocalRead L b i F :=
  fun _ _ _ _ hx hσ => hf _ _ _ _ (fun j hj => hx j (window_mono i ht hj))
    (fun w hw => hσ w (window_mono i ht hw))

omit [Fintype A] in
theorem LocalRead.outer {F : Word A R → Ω → ℝ} (hf : LocalRead L t i F)
    (hi : i ∉ box n) (hb : u+t ≤ n) {x y : Word A R} {σ τ : Ω}
    (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend y j)
    (hσ : ∀ w, index 0 L w ∉ box u → σ w = τ w) : F x σ = F y τ :=
  hf _ _ _ _ (fun j hj => hx j (window_away hi hb hj)) fun w hw => hσ w (window_away hi hb hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
