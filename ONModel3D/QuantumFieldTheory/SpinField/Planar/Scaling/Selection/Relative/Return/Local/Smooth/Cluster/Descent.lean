module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step

/-! Replace the fine positions of the distant labels and of the cluster by
their ancestors at the scale of the cluster. The total error is smaller than
any prescribed power of the ratio of the two scales. -/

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

variable {k p q : ℕ} {T : ℝ}

open Product (indices groupedSeries pathInput representative stage defect joint)

private theorem geometric_tail {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (l n : ℕ) (hl : l ≤ n) :
    ∑ t ∈ range l, ρ^(n-(t+1)) ≤ 2*ρ^(n-l) := by
  induction l with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ l ih =>
    rw [sum_range_succ]
    have h := ih (by omega)
    have he : ρ^(n-l) = ρ^(n-(l+1))*ρ := by rw [← pow_succ]; congr 1; omega
    have hp : 0 ≤ ρ^(n-(l+1)) := by positivity
    rw [he] at h
    nlinarith

private theorem defect_sub (f : Fin p → Test) (c d : Test) (y : Fin (p+1) → Site) :
    defect a M (Fin.cons (c-d) f) y = defect a M (Fin.cons c f) y - defect a M (Fin.cons d f) y := by
  have h (z : Test) : defect a M (Fin.cons z f) y = a.eval M (reading s.dynamics.Q
      (Product.clusterError s (indices p) f (y ∘ Fin.succ) z (y 0))) := by
    rw [defect,step_cluster]
    rfl
  rw [h,h,h,← map_sub,← map_sub]
  congr 2
  simp only [Product.clusterError,map_sub,← Pair.multiplySeries_apply]
  abel

private theorem input_cons (c : Site) (t : ℕ) (X : Fin (p+1) → Site) (x : Test) (f : Fin p → Test) :
    (fun i => pathInput a M (X i+c) t ((Fin.cons x f : Fin (p+1) → Test) i)) =
      Fin.cons (pathInput a M (X 0+c) t x) (fun i => pathInput a M (X i.succ+c) t (f i)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem descent (h : Available s) (V : Spectrum s T) (O : Fin p → Label s) (P : Fin q → Label s)
    {K : ℝ} (hK : 0 ≤ K) (D e A : ℕ) (L : Dual ℝ B) :
    ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ), l+N ≤ n' → n = n'+e →
      ∀ (X : Fin (p+1) → Site) (w : Fin q → Site) (c : Site), c ∈ box (radius m n') →
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (X i+c) n') → (∀ i, Band.Path.Ready m D (w i+(X 0+c)) l) →
      let F : Fin (p+1) → Test :=
        Fin.cons (V.high (groupedSeries s (indices q) (batch P n) w)) (batch O n)
      |L (joint a M F X) - L (stage a M (indices (p+1)) F X c l)| ≤ C*((b^A)⁻¹)^(n'-l) := by
  have hb := base_one v
  have hb₂ : (2:ℝ) ≤ b := v.wide.le
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  let G := clusterGrowth O+(clusterGrowth P+bandGrowth T)
  let θ := (b^(G+(A+1)))⁻¹
  have hθ : 0 < θ := by positivity
  let ρ := (b^(A+1))⁻¹
  have hρ : 0 ≤ ρ := by positivity
  have hρ₂ : ρ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (hb₂.trans (le_self_pow₀ hb.le (Nat.succ_ne_zero A)))
  have hρA : ρ ≤ (b^A)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_succ A))
  have hGθ : b^G*θ = ρ := by
    change b^G*(b^(G+(A+1)))⁻¹ = (b^(A+1))⁻¹
    rw [pow_add b G (A+1),mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := cluster_step a M h O P hK D L hθ
  obtain ⟨l₂,j₂,hj₂,C₂,hC₂,h₂⟩ := Product.joint_bound a M L (p+1) (K+2) ((G+(A+1):ℕ):ℝ)
  choose E₂ hE₂ he₂ using fun i => input_walk_growth a M h (O i) D l₂ hj₂
  obtain ⟨E₃,hE₃,he₃⟩ := cluster_high a M h V P K D (l₂+1) hj₂
  let Z := (4*2^l₂:ℝ)*((m:ℝ)+2)^(l₂+1)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hP₂ : 0 ≤ ∏ i, E₂ i := prod_nonneg fun i _ => hE₂ i
  let C := C₁+C₂*((Z*E₃)*∏ i, E₂ i)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C*(b^G)^(e+1)*2,by positivity,N₁+1,fun n l n' hl hn X w c hc hX hX' hw hw' hr hrw => ?_⟩
  intro F
  let x := groupedSeries s (indices q) (batch P n) w
  have hθ' : b^(-((G+(A+1):ℕ):ℝ)) = θ := by rw [Real.rpow_neg hb₀.le,Real.rpow_natCast]
  have hr₀ : Band.Path.Ready m D (X 0+c) l := ready_mono (by omega) (hr 0)
  have hstep (t : ℕ) (ht : t < l) :
      |L (stage a M (indices (p+1)) F X c t) - L (stage a M (indices (p+1)) F X c (t+1))| ≤
        C*(b^G)^(e+1)*ρ^(n'-(t+1)) := by
    let y := Band.Path.placed m c (t+1) X
    let f : Fin p → Test := fun i => pathInput a M (X i.succ+c) t (batch O n i)
    have hs : L (stage a M (indices (p+1)) F X c t) - L (stage a M (indices (p+1)) F X c (t+1)) =
        L (defect a M (Fin.cons (pathInput a M (X 0+c) t x) f) y) -
          L (defect a M (Fin.cons (pathInput a M (X 0+c) t (V.low x)) f) y) := by
      rw [← map_sub,← map_sub,Product.stage_step,← defect_sub]
      change L (defect a M (fun i => pathInput a M (X i+c) t (F i)) y) = _
      rw [input_cons]
      congr 3
      rw [pathInput,pathInput,pathInput,V.high_apply,walk_sub,Product.representative_sub,map_sub]
    have hfirst : |L (defect a M (fun i => pathInput a M (X i+c) t
        ((Fin.cons x (batch O n) : Fin (p+1) → Test) i)) y)| ≤
          C₁*(b^(clusterGrowth O+clusterGrowth P))^(n-t)*θ^(n'-(t+1)) :=
      h₁ n l n' t ht (by omega) (by omega) X w c hc hX hX' hw hw' hr hrw
    rw [input_cons] at hfirst
    have hy : Product.Placed m (K+2) (n'-(t+1)) y :=
      ⟨Band.Path.placed_norm_le hc hX (by omega),fun h₀ i j hij =>
        Band.Path.placed_sep hm (by omega) (hX' i j hij)⟩
    have hsecond := (h₂ _ y hy (Fin.cons (pathInput a M (X 0+c) t (V.low x)) f)).1
    rw [hθ',Fin.prod_univ_succ] at hsecond
    simp only [Fin.cons_zero,Fin.cons_succ] at hsecond
    have hlow : amount v M l₂ j₂ (pathInput a M (X 0+c) t (V.low x)) ≤
        Z*E₃*(b^(clusterGrowth P+bandGrowth T))^(n-t) := by
      refine (Product.shift_amount v M l₂ hj₂ _ _).trans ?_
      have hd : ‖Digit.Hole.digit m t (X 0+c)‖ ≤ (m:ℝ) :=
        mem_box_norm.mp (Digit.Hole.digit_mem m t (X 0+c))
      rw [mul_assoc Z]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add hd le_rfl) _) (by positivity))
        ((he₃ (X 0+c) w n l (by omega) hw hw' hrw hr₀).2 t ht.le) (amount_nonneg ..) hZ
    have hf : ∏ i, amount v M l₂ j₂ (f i) ≤ (∏ i, E₂ i)*(b^clusterGrowth O)^(n-t) := by
      rw [← growth_prod O (n-t),← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ =>
        he₂ i _ n t (by omega) (ready_mono (by omega) (hr i.succ))
    have hpow : (b^G)^(n-t)*θ^(n'-(t+1)) = (b^G)^(e+1)*ρ^(n'-(t+1)) := by
      rw [← hGθ,mul_pow,← mul_assoc,← pow_add]
      congr 2
      omega
    have hfirst' : (b^(clusterGrowth O+clusterGrowth P))^(n-t) ≤ (b^G)^(n-t) :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le (by dsimp only [G]; omega)) _
    rw [hs,mul_assoc,← hpow]
    refine (abs_sub _ _).trans ?_
    dsimp only [C]
    rw [add_mul]
    refine add_le_add (hfirst.trans ?_) (hsecond.trans ?_)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfirst' (by positivity)) hC₁
    · calc
        _ ≤ C₂*((Z*E₃*(b^(clusterGrowth P+bandGrowth T))^(n-t))*
            ((∏ i, E₂ i)*(b^clusterGrowth O)^(n-t)))*θ^(n'-(t+1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hlow hf
            (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)) hC₂) (by positivity)
        _ = _ := by dsimp only [G]; rw [pow_add b (clusterGrowth O),mul_pow]; ring
  have h₀ : joint a M F X = stage a M (indices (p+1)) F X c 0 :=
    (Product.stage_zero a M (indices (p+1)) F X c).symm
  rw [h₀,← sum_range_sub' (fun t => L (stage a M (indices (p+1)) F X c t))]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t ht =>
    hstep t (mem_range.mp ht)).trans ?_)
  rw [← mul_sum,mul_assoc (C*(b^G)^(e+1))]
  refine mul_le_mul_of_nonneg_left ((geometric_tail hρ hρ₂ l n' (by omega)).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρA _) two_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
