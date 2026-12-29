module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Group
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading

/-! Clusters of families are bounded at their own scale, with an exponent for
the high part that does not depend on the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {T : ℝ} {k p q : ℕ}

theorem cluster_full (h : Available s) (P : Fin q → Family a M) (K : ℝ) (D k : ℕ) {p : ℕ}
    (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (w : Fin q → Site) (n l : ℕ), l ≤ n →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (w i+u) l) →
        amount v M k p (Product.representative a M (Band.Path.walk s u l
          (Product.groupedSeries s (Product.indices q) (batch P n) w))) ≤
            C*(b^clusterGrowth P)^(n-l) := by
  obtain ⟨V⟩ := h.2 3 le_rfl
  obtain ⟨C₁,hC₁,h₁⟩ := rest_growth a M h P K D k hp
  obtain ⟨l₀,j₀,hj₀,C₂,hC₂,h₂⟩ := rep_amount a M V h.1 k hp
  obtain ⟨l₁,j₁,hj₁,C₃,hC₃,h₃⟩ := Product.joint_amount (M := M) s q (K+2) 0 l₀ hj₀
  choose C₄ hC₄ h₄ using fun i => (P i).grows D l₁ hj₁
  have hC : 0 ≤ ∏ i, C₄ i := prod_nonneg fun i _ => hC₄ i
  refine ⟨C₁+C₂*(C₃*∏ i, C₄ i),by positivity,fun u w n l hl hw hd hr => ?_⟩
  let c := Digit.Hole.residue m l u
  let y := Band.Path.placed m c l w
  let f (i) := Band.Path.walk s (w i+u) l (batch P n i)
  let g (i) := Product.representative a M (f i)
  have hc : c ∈ box (radius m l) := Digit.Hole.residue_mem m l u
  have hg : Product.representative a M (Product.groupedSeries s (Product.indices q) f y) =
      Product.representative a M (Product.groupedSeries s (Product.indices q) g y) :=
    Product.representative_congr a M (Product.group_agrees a M _ fun i =>
      (Product.representative_agrees a M (f i)).symm.map (linear (S (y i))))
  have hy : Product.Placed m (K+2) 0 y :=
    ⟨fun i => by simpa only [Nat.sub_self] using Band.Path.placed_norm_le hc hw le_rfl i,
      fun h₀ => (Nat.lt_irrefl 0 h₀).elim⟩
  have hs : Product.representative a M (Band.Path.walk s u l
        (Product.groupedSeries s (Product.indices q) (batch P n) w)) =
      Product.representative a M (clusterRest s (batch P n) w u l) +
        Product.representative a M (Product.groupedSeries s (Product.indices q) g y) := by
    rw [← hg,clusterRest,Product.representative_sub,sub_add_cancel]
  rw [hs,add_mul]
  refine (Product.amount_add v M k hp _ _).trans (add_le_add
    (h₁ u w n l l le_rfl hl hw hd hr) ?_)
  have hq : ∏ i, amount v M l₁ j₁ (g i) ≤ (∏ i, C₄ i)*(b^clusterGrowth P)^(n-l) := by
    rw [← growth_prod P (n-l),← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => h₄ i _ n l hl (hr i)
  calc
    _ ≤ C₂*(C₃*((∏ i, C₄ i)*(b^clusterGrowth P)^(n-l))) :=
      (h₂ _).trans (mul_le_mul_of_nonneg_left (((h₃ 0 y hy g).2 rfl).trans
        (mul_le_mul_of_nonneg_left hq hC₃)) hC₂)
    _ = _ := by ring

theorem cluster_low (h : Available s) (V : Spectrum s T) (P : Fin q → Family a M) (K : ℝ) (D : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (w : Fin q → Site) (n l : ℕ), l ≤ n →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (w i+u) l) →
        lowSize a M V (((posterior s)^l)
          (Product.groupedSeries s (Product.indices q) (batch P n) w)) ≤
            C*(b^clusterGrowth P)^(n-l) := by
  obtain ⟨k,p,hp,C₁,hC₁,h₁⟩ := lowSize_shift a M V
  obtain ⟨C₂,hC₂,h₂⟩ := cluster_full a M h P K D k hp
  refine ⟨C₁*C₂,mul_nonneg hC₁ hC₂,fun u w n l hl hw hd hr => ?_⟩
  let c := Digit.Hole.residue m l u
  let x := Product.groupedSeries s (Product.indices q) (batch P n) w
  have hc : -c ∈ box (radius m l) := by
    rw [mem_box_norm,norm_neg]
    exact mem_box_norm.mp (Digit.Hole.residue_mem m l u)
  have he := h₁ l (linear (S c) x) (-c) hc
  have hz : linear (S (-c)) (linear (S c) x) = x := by
    rw [Product.shift_add_apply,neg_add_cancel,Meet.Restart.Layer.shiftMap_zero]
    exact Series.ext fun _ => rfl
  rw [hz] at he
  exact (he.trans (mul_le_mul_of_nonneg_left (h₂ u w n l hl hw hd hr) hC₁)).trans_eq
    (mul_assoc ..).symm

/-- After reaching its own scale the high part grows with an exponent
independent of the cutoff, while its low part before that scale may use it. -/
theorem cluster_high (h : Available s) (V : Spectrum s T) (P : Fin q → Family a M) (K : ℝ)
    (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (w : Fin q → Site) (n l : ℕ), l ≤ n →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (w i+u) l) → Band.Path.Ready m D u l →
      let x := Product.groupedSeries s (Product.indices q) (batch P n) w
      amount v M k p (Product.representative a M (Band.Path.walk s u l (V.high x))) ≤
          C*(b^(clusterGrowth P+3))^(n-l) ∧
        ∀ t ≤ l, amount v M k p (Product.representative a M (Band.Path.walk s u t (V.low x))) ≤
          C*(b^(clusterGrowth P+bandGrowth T))^(n-t) := by
  have hb := base_one v
  obtain ⟨C₁,hC₁,h₁⟩ := cluster_full a M h P K D k hp
  obtain ⟨C₂,hC₂,h₂⟩ := cluster_low a M h V P K D
  obtain ⟨C₃,hC₃,h₃⟩ := low_walk a M h V D k hp
  refine ⟨C₁+C₃*C₂,by positivity,fun u w n l hl hw hd hr hu => ?_⟩
  intro x
  have hx := h₂ u w n l hl hw hd hr
  constructor
  · have hs : Product.representative a M (Band.Path.walk s u l (V.high x)) =
        Product.representative a M (Band.Path.walk s u l x) -
          Product.representative a M (Band.Path.walk s u l (V.low x)) := by
      rw [V.high_apply,walk_sub,Product.representative_sub]
    rw [hs,add_mul]
    refine (Product.amount_sub v M k hp _ _).trans (add_le_add ?_ ?_)
    · refine (h₁ u w n l hl hw hd hr).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_add_right ..)) _
    · refine ((h₃ u x n l l le_rfl hl hu).2 rfl).trans ?_
      calc
        _ ≤ C₃*(C₂*(b^clusterGrowth P)^(n-l))*(b^3)^(n-l) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC₃) (by positivity)
        _ = _ := by rw [pow_add,mul_pow]; ring
  · intro t ht
    refine ((h₃ u x n l t ht hl (ready_mono ht hu)).1).trans ?_
    have hq : (b^clusterGrowth P)^(n-l) ≤ (b^clusterGrowth P)^(n-t) :=
      pow_le_pow_right₀ (one_le_pow₀ hb.le) (by omega)
    calc
      _ ≤ C₃*(C₂*(b^clusterGrowth P)^(n-t))*(b^bandGrowth T)^(n-t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hx.trans (mul_le_mul_of_nonneg_left hq hC₂)) hC₃) (by positivity)
      _ = C₃*C₂*(b^(clusterGrowth P+bandGrowth T))^(n-t) := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family
end
