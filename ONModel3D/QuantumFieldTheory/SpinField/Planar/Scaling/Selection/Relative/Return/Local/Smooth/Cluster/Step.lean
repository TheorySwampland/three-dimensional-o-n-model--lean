module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step

/-! One step separates the distant labels from a moved cluster. The
cluster is the product of its moved inputs up to a small remainder, so its
size does not enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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

variable {k p q : ℕ}

open Product (indices clusterError groupedSeries stepError pathInput representative Agrees)
open LocalTest (blend_comm blend_unit)

theorem indices_succ (p : ℕ) : indices (p+1) = 0 :: (indices p).map Fin.succ := by
  rw [indices,List.ofFn_succ,indices,List.map_ofFn]
  rfl

theorem step_cluster (g : Fin (p+1) → Test) (y : Fin (p+1) → Site) :
    stepError s (indices (p+1)) g y =
      clusterError s (indices p) (g ∘ Fin.succ) (y ∘ Fin.succ) (g 0) (y 0) := by
  rw [stepError,indices_succ,Product.groupedSeries_cons,Product.groupedSeries_cons,
    Product.grouped_map,Product.grouped_map,clusterError,blend_comm,
    blend_comm (linear (S (y 0)) (posterior s (g 0)))]
  rfl

private theorem cluster_add (H : List (Fin p)) (f : Fin p → Test) (y : Fin p → Site)
    (c d : Test) (u : Site) :
    clusterError s H f y (c+d) u = clusterError s H f y c u + clusterError s H f y d u := by
  simp only [clusterError,map_add,← Pair.multiplySeries_apply]
  abel

private theorem cluster_agrees (H : List (Fin p)) (f : Fin p → Test) (y : Fin p → Site)
    {c d : Test} (h : Agrees a M c d) (u : Site) :
    Agrees a M (clusterError s H f y c u) (clusterError s H f y d u) :=
  (((Agrees.refl _).product (h.map _)).map (posterior s)).sub
    ((Agrees.refl _).product ((h.map (posterior s)).map _))

private theorem add_agrees {x y z w : Test} (h : Agrees a M x y) (h' : Agrees a M z w) :
    Agrees a M (x+z) (y+w) := by
  intro J
  simp only [map_add,h J,h' J]

private theorem single_group (c : Test) :
    groupedSeries s (indices 1) (fun _ => c) (fun _ => 0) = c := by
  have h : indices 1 = [0] := rfl
  rw [h,Product.groupedSeries_cons]
  change blend _ (embed (Meet.Restart.Layer.unitTest v.estimates)) = c
  rw [Meet.Restart.Layer.shiftMap_zero]
  refine (blend_unit _ v.estimates).trans ?_
  exact Series.ext fun _ => rfl

private theorem moved_cluster (f : Fin q → Test) (w : Fin q → Site) (u : Site) (t : ℕ) :
    let d := Digit.Hole.digit m t u
    let y := Band.Path.placed m (Digit.Hole.residue m t u) t w
    Agrees a M (pathInput a M u t (groupedSeries s (indices q) f w))
      (linear (S d) (representative a M (clusterRest s f w u t)) +
        groupedSeries s (indices q)
          (fun i => representative a M (Band.Path.walk s (w i+u) t (f i))) (fun i => d+y i)) := by
  intro d y
  refine ((Product.representative_agrees a M _).map (linear (S d))).trans ?_
  have hs : Band.Path.walk s u t (groupedSeries s (indices q) f w) = clusterRest s f w u t +
      groupedSeries s (indices q) (fun i => Band.Path.walk s (w i+u) t (f i)) y := by
    rw [clusterRest,sub_add_cancel]
  rw [hs,map_add,Product.groupedSeries_shift]
  exact add_agrees a M ((Product.representative_agrees a M _).symm.map _)
    (Product.group_agrees a M _ fun i => (Product.representative_agrees a M _).symm.map _)

private theorem small_shift {K : ℝ} (_hK : 0 ≤ K) (hb : 1 < b) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (l n' t : ℕ), t < l → l+N ≤ n' → ∀ (w : Fin q → Site) (u : Site),
      (∀ i, ‖w i‖ ≤ K*b^l) → ∀ i,
        ‖Digit.Hole.digit m t u + Band.Path.placed m (Digit.Hole.residue m t u) t w i‖ ≤
          b^(n'-(t+1)+1)/4 := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (4*(K+2+b)) hb
  refine ⟨N+1,by omega,fun l n' t ht hl w u hw i => ?_⟩
  have hd : ‖Digit.Hole.digit m t u‖ ≤ b := by
    refine (mem_box_norm.mp (Digit.Hole.digit_mem m t u)).trans ?_
    unfold width
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy := Band.Path.placed_norm_le (box_mono ht.le (Digit.Hole.residue_mem m t u)) hw ht.le i
  have h₁ : 1 ≤ b^(l-t) := one_le_pow₀ hb.le
  have h₂ : b^(l-t)*b^N ≤ b^(n'-(t+1)+1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hb.le (by omega)
  refine (norm_add_le _ _).trans ((add_le_add hd hy).trans ?_)
  have hb₀ := zero_lt_one.trans hb
  nlinarith

theorem cluster_step (h : Available s) (O : Fin p → Label s) (P : Fin q → Label s)
    {K : ℝ} (hK : 0 ≤ K) (D : ℕ) (L : Dual ℝ B) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' t : ℕ), t < l → l+N ≤ n' → n' ≤ n →
      ∀ (X : Fin (p+1) → Site) (w : Fin q → Site) (c : Site), c ∈ box (radius m n') →
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (X i+c) n') → (∀ i, Band.Path.Ready m D (w i+(X 0+c)) l) →
      let F : Fin (p+1) → Test := Fin.cons (groupedSeries s (indices q) (batch P n) w) (batch O n)
      |L (Product.defect a M (fun i => pathInput a M (X i+c) t (F i))
          (Band.Path.placed m c (t+1) X))| ≤
        C*(b^(clusterGrowth O+clusterGrowth P))^(n-t)*θ^(n'-(t+1)) := by
  have hb := base_one v
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  have hK' : 0 ≤ K+2 := by linarith
  obtain ⟨l₀,j₀,hj₀,C₀,hC₀,h₀⟩ := Product.reading_amount a M L
  obtain ⟨l₁,j₁,hj₁,C₁,hC₁,N₁,h₁⟩ := Product.cluster_decay (q := 1) s M hK' (indices p)
    Product.indices_nodup l₀ hj₀ hθ
  obtain ⟨l₂,j₂,hj₂,C₂,hC₂,N₂,h₂⟩ := Product.cluster_decay (q := q) s M hK' (indices p)
    Product.indices_nodup l₀ hj₀ hθ
  choose E₁ hE₁ he₁ using fun i => input_walk_growth a M h (O i) D l₁ hj₁
  choose E₂ hE₂ he₂ using fun i => input_walk_growth a M h (O i) D l₂ hj₂
  obtain ⟨E₃,hE₃,he₃⟩ := rest_growth a M h P K D (l₁+1) hj₁
  choose E₄ hE₄ he₄ using fun i => walk_growth a M h (P i) D l₂ hj₂
  obtain ⟨N₃,hN₃,hsmall⟩ := small_shift (m := m) (q := q) hK hb
  let Z := (4*2^l₁:ℝ)*((m:ℝ)+2)^(l₁+1)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hP₁ : 0 ≤ ∏ i, E₁ i := prod_nonneg fun i _ => hE₁ i
  have hP₂ : 0 ≤ ∏ i, E₂ i := prod_nonneg fun i _ => hE₂ i
  have hP₄ : 0 ≤ ∏ i, E₄ i := prod_nonneg fun i _ => hE₄ i
  refine ⟨C₀*(C₁*((∏ i, E₁ i)*(Z*E₃))+C₂*((∏ i, E₂ i)*∏ i, E₄ i)),by positivity,
    max N₁ (max N₂ N₃),?_⟩
  intro n l n' t ht hl hn X w c hc hX hX' hw hw' hr hrw F
  let u := X 0+c
  let y := Band.Path.placed m c (t+1) X
  let k := n'-(t+1)
  let f : Fin p → Test := fun i => pathInput a M (X i.succ+c) t (batch O n i)
  let ρ := linear (S (Digit.Hole.digit m t u)) (representative a M (clusterRest s (batch P n) w u t))
  let g := fun i => representative a M (Band.Path.walk s (w i+u) t (batch P n i))
  let w' := fun i => Digit.Hole.digit m t u + Band.Path.placed m (Digit.Hole.residue m t u) t w i
  have hk₁ : N₁ ≤ k := by have := le_max_left N₁ (max N₂ N₃); omega
  have hk₂ : N₂ ≤ k := by
    have := (le_max_left N₂ N₃).trans (le_max_right N₁ (max N₂ N₃)); omega
  have hk₃ : N₃ ≤ k := by
    have := (le_max_right N₂ N₃).trans (le_max_right N₁ (max N₂ N₃)); omega
  have hgap (i j) (hij : i ≠ j) : b^k/2 ≤ ‖y i-y j‖ :=
    Band.Path.placed_sep hm (by omega) (hX' i j hij)
  have hrad (i) : ‖y i‖ ≤ (K+2)*b^k := Band.Path.placed_norm_le hc hX (by omega) i
  have ha {z : ℕ} {w₀ : Fin z → Site} (hz : ∀ i, ‖w₀ i‖ ≤ b^(k+1)/4) :
      Product.Around m (K+2) k (y ∘ Fin.succ) (y 0) w₀ :=
    ⟨fun i => hrad i.succ,hrad 0,fun i j hij => hgap _ _ fun h => hij (Fin.succ_injective _ h),
      fun i => hgap _ _ (Fin.succ_ne_zero i),hz⟩
  have hsplit : L (Product.defect a M (fun i => pathInput a M (X i+c) t (F i)) y) =
      L (a.eval M (reading s.dynamics.Q (clusterError s (indices p) f (y ∘ Fin.succ)
          (groupedSeries s (indices 1) (fun _ => ρ) (fun _ => 0)) (y 0)))) +
        L (a.eval M (reading s.dynamics.Q (clusterError s (indices p) f (y ∘ Fin.succ)
          (groupedSeries s (indices q) g w') (y 0)))) := by
    rw [single_group,← map_add,← map_add,← map_add,← cluster_add,Product.defect,step_cluster]
    exact congrArg L ((cluster_agrees a M (indices p) f (y ∘ Fin.succ)
      (moved_cluster a M (batch P n) w u t) (y 0)).scalar (reading s.dynamics.Q))
  have hready (i) : Band.Path.Ready m D (X i+c) t := ready_mono (by omega) (hr i)
  have hf₁ : ((indices p).map fun i => amount v M l₁ j₁ (f i)).prod ≤
      (∏ i, E₁ i)*(b^clusterGrowth O)^(n-t) := by
    rw [Product.indices_prod,← growth_prod O (n-t),← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => he₁ i _ n t (by omega) (hready i.succ)
  have hf₂ : ((indices p).map fun i => amount v M l₂ j₂ (f i)).prod ≤
      (∏ i, E₂ i)*(b^clusterGrowth O)^(n-t) := by
    rw [Product.indices_prod,← growth_prod O (n-t),← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ => he₂ i _ n t (by omega) (hready i.succ)
  have hρ : amount v M l₁ j₁ ρ ≤ Z*E₃*(b^clusterGrowth P)^(n-t) := by
    refine (Product.shift_amount v M l₁ hj₁ _ _).trans ?_
    have hd : ‖Digit.Hole.digit m t u‖ ≤ (m:ℝ) := mem_box_norm.mp (Digit.Hole.digit_mem m t u)
    rw [mul_assoc Z]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add hd le_rfl) _) (by positivity))
      (he₃ u w n l t ht.le (by omega) hw hw' fun i => ready_mono ht.le (hrw i))
      (amount_nonneg ..) hZ
  have hg : ∏ i, amount v M l₂ j₂ (g i) ≤ (∏ i, E₄ i)*(b^clusterGrowth P)^(n-t) := by
    rw [← growth_prod P (n-t),← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ =>
      he₄ i _ n t (by omega) (ready_mono ht.le (hrw i))
  have hb₁ := h₁ k hk₁ (y ∘ Fin.succ) (y 0) (fun _ => 0)
    (ha fun _ => by rw [norm_zero]; positivity) f (fun _ => ρ)
  have hb₂ := h₂ k hk₂ (y ∘ Fin.succ) (y 0) w'
    (ha (hsmall l n' t ht (by omega) w u hw)) f g
  rw [Product.supply] at hb₁ hb₂
  rw [Fin.prod_univ_one] at hb₁
  have hG : (b^(clusterGrowth O+clusterGrowth P))^(n-t) =
      (b^clusterGrowth O)^(n-t)*(b^clusterGrowth P)^(n-t) := by rw [pow_add,mul_pow]
  have hθk : 0 ≤ θ^k := by positivity
  rw [hsplit,hG]
  refine (abs_add_le _ _).trans ((add_le_add (h₀ _) (h₀ _)).trans ?_)
  rw [← mul_add]
  have hs₁ : _ ≤ C₁*θ^k*(((∏ i, E₁ i)*(b^clusterGrowth O)^(n-t))*(Z*E₃*(b^clusterGrowth P)^(n-t))) :=
    hb₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul hf₁ hρ (amount_nonneg ..) (by positivity))
      (by positivity))
  have hs₂ : _ ≤ C₂*θ^k*(((∏ i, E₂ i)*(b^clusterGrowth O)^(n-t))*((∏ i, E₄ i)*(b^clusterGrowth P)^(n-t))) :=
    hb₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul hf₂ hg
      (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) hC₀).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
