module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Slot
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Grid

/-! The differentiated mixed kernel on a grid, with the new slot restricted to the neutral summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

local instance jetGridGroup (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance jetGridSpace (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior separation)
open UniqueCFT.Rigidity (Ward.approximation Ward.regulated Ward.logRadius Ward.GridValue Ward.FinitePart
  Ward.Removable Ward.Small Ward.average Ward.insert Ward.extendSlots)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel Grid.point)
open MeasureTheory (Integrable)

section
variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

variable (Y : (Fin r ⊕ Fin 2) → Label s) (hY : ∀ j, Y (.inl j) = Smooth.neutral p w j)

/-- The part of a functional that reads one weight of labels. -/
def weight (ℓ : Dual ℝ (Jet ℂ n)) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q → (Fin r ⊕ Fin 2)) : Dual ℝ (Jet ℂ n) :=
  ℓ.comp (LinearMap.mulLeft ℝ (∏ l, c l (i l)))

include hY in
theorem sum_insert (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (u : Fin r → Jet ℂ n) (x : Region q) (y : Vector) :
    incoming a M Y φ q (UniqueCFT.Rigidity.Profile.extend x y) (Ward.extendSlots c (pad r n u)) =
      ∑ i : Fin q → (Fin r ⊕ Fin 2), ∑ j : Fin r, (∏ l, c l (i l))*u j *
        (φ (Smooth.kernel a M (Fin.cons (Smooth.neutral p w j) fun l => Y (i l)) (front y x))).val := by
  rw [incoming_extend,mixed,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (q+1) => (Fin r ⊕ Fin 2)),
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  have hl (j : (Fin r ⊕ Fin 2)) : (fun l => Y (Fin.consEquiv (fun _ : Fin (q+1) => (Fin r ⊕ Fin 2)) (j,i) l)) =
      Fin.cons (Y j) fun l => Y (i l) := by
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  have hc (j : (Fin r ⊕ Fin 2)) : (∏ l, ((Fin.cons (pad r n u) c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) l)
      (Fin.consEquiv (fun _ : Fin (q+1) => (Fin r ⊕ Fin 2)) (j,i) l)) =
      (pad r n u j)*(∏ l, c l (i l)) := by
    rw [Fin.prod_univ_succ]
    rfl
  have hz (j : Fin 2) : pad r n u (.inr j) = 0 := rfl
  have ht (j : Fin r) : pad r n u (.inl j) = u j := rfl
  simp only [hl,hc,hz,ht,hY,zero_mul,sum_const_zero,add_zero]
  exact sum_congr rfl fun j _ => congrArg (· * _) (mul_comm _ _)

include hY in
theorem regulated_sum (h : Available s) {χ : Vector → ℝ} {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ d : ℕ) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (ℓ : Dual ℝ (Jet ℂ n))
    (hW : Shielded (exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d))
      (Grid.point (width m) t₀ (meshOf y))) :
    ℓ (Ward.regulated χ ((b⁻¹)^d) (incoming a M Y (lower a M ψ) q) (pad r n u)
      (Grid.point (width m) t₀ (meshOf y)) c) =
      ∑ i : Fin q → (Fin r ⊕ Fin 2), cutIntegral p (fun l => Y (i l)) w ψ u χ
        (Grid.point (width m) t₀ (meshOf y)) (weight ℓ c i) d := by
  let x := Grid.point (width m) t₀ (meshOf y)
  let W := exterior χ x ((b⁻¹)^d)
  let k (j : Fin r) (i : Fin q → (Fin r ⊕ Fin 2)) (t : Vector) := Smooth.kernel a M
    (Fin.cons (Smooth.neutral p w j) fun l => Y (i l)) (front t x)
  let T (j : Fin r) (i : Fin q → (Fin r ⊕ Fin 2)) : B →ₗ[ℝ] Jet ℂ n :=
    (LinearMap.mulLeft ℝ ((∏ l, c l (i l))*u j)).comp (Pair.jetRead a M (lower a M ψ)).toLinearMap
  have hk (t : Vector) : incoming a M Y (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
      (Ward.extendSlots c (pad r n u)) = ∑ i : Fin q → (Fin r ⊕ Fin 2), ∑ j, T j i (k j i t) := by
    exact sum_insert p Y hY (lower a M ψ) c u x t
  have hi (i : Fin q → (Fin r ⊕ Fin 2)) (j : Fin r) : Integrable fun t => W t • T j i (k j i t) :=
    front_integrable p h _ hy t₀ j (T j i) hW
  have hs (t : Vector) : W t • incoming a M Y (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
      (Ward.extendSlots c (pad r n u)) = ∑ i : Fin q → (Fin r ⊕ Fin 2), ∑ j, W t • T j i (k j i t) := by
    rw [hk,smul_sum]
    exact sum_congr rfl fun i _ => smul_sum
  have hint : Integrable fun t => ∑ i : Fin q → (Fin r ⊕ Fin 2), ∑ j, W t • T j i (k j i t) :=
    MeasureTheory.integrable_finsetSum univ fun i _ => MeasureTheory.integrable_finsetSum univ fun j _ => hi i j
  let ℓ' : Jet ℂ n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have hcomm := ℓ'.integral_comp_comm hint
  change ℓ' (∫ t, W t • incoming a M Y (lower a M ψ) q (UniqueCFT.Rigidity.Profile.extend x t)
    (Ward.extendSlots c (pad r n u))) = _
  simp only [hs]
  rw [← hcomm]
  have he (t : Vector) : ℓ' (∑ i : Fin q → (Fin r ⊕ Fin 2), ∑ j, W t • T j i (k j i t)) =
      ∑ i : Fin q → (Fin r ⊕ Fin 2), W t*∑ j, weigh a M (lower a M ψ) (weight ℓ c i) (u j) (k j i t) := by
    change ℓ _ = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    refine congrArg (W t*·) (congrArg ℓ ?_)
    exact mul_assoc _ _ _
  simp only [he]
  refine MeasureTheory.integral_finsetSum univ fun i _ => ?_
  have hj (t : Vector) : W t*∑ j, weigh a M (lower a M ψ) (weight ℓ c i) (u j) (k j i t) =
      ∑ j, W t*weigh a M (lower a M ψ) (weight ℓ c i) (u j) (k j i t) := mul_sum ..
  simp only [hj]
  exact MeasureTheory.integrable_finsetSum univ fun j _ => (far_limit a M p w h _ hy t₀ j
    (weigh a M (lower a M ψ) (weight ℓ c i) (u j)) hW).1

end

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

variable (Y : (Fin r ⊕ Fin 2) → Label s) (hY : ∀ j, Y (.inl j) = Smooth.neutral p w j)
    {Γ : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n} {G : ℕ → (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n}
    {J : ℝ → ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] ((Fin r ⊕ Fin 2) → Jet ℂ n)}
    (hJ : ∀ d : ℕ, J (Ward.logRadius (width m : ℝ)⁻¹ d) = matrix fun j i => G d j i - Γ j i)

def connection (Γ : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) :
    ((Fin r ⊕ Fin 2) → Jet ℂ (n+1)) →L[ℝ] (Fin r ⊕ Fin 2) → Jet ℂ n :=
  dot r n + (matrix Γ).comp (project r n)

def part (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (G : ℕ → (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q → (Fin r ⊕ Fin 2)) (x : Region q)
    (ℓ : Dual ℝ (Jet ℂ n)) (d : ℕ) : ℝ :=
  ∑ l, ℓ (row Y ψ i x G l d)

include hY hJ

set_option maxHeartbeats 700000 in
theorem approximation (h : Available s) {χ : Vector → ℝ}
    {y : Fin q → Site} (hy : Function.Injective y) (t₀ d : ℕ) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ (n+1))
    (ℓ : Dual ℝ (Jet ℂ n)) (hW : Shielded (exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d))
      (Grid.point (width m) t₀ (meshOf y))) :
    let x := Grid.point (width m) t₀ (meshOf y)
    ℓ (Ward.approximation χ b⁻¹ (project r n) (connection Γ) J
      (mixed a M Y (lower a M ψ) q) (incoming a M Y (lower a M ψ) q) (pad r n u) d x c) =
      ∑ l, ℓ (mixed a M Y (lower a M ψ) q x (Function.update (project r n ∘ c) l
        (dot r n (c l)))) +
      ∑ i : Fin q → (Fin r ⊕ Fin 2), (cutIntegral p (fun l => Y (i l)) w ψ u χ x
          (weight ℓ (project r n ∘ c) i) d+
        part Y ψ G i x (weight ℓ (project r n ∘ c) i) d) := by
  intro x
  have hb : (0:ℝ) < b⁻¹ := inv_pos.mpr (zero_lt_one.trans (Smooth.base_one v))
  let C := project r n ∘ c
  let K := mixed a M Y (lower a M ψ) q x
  have hK := slots a M Y (lower a M ψ) x
  have hslot (l : Fin q) : K (Function.update C l (J (Ward.logRadius b⁻¹ d) (C l)))+
      K (Function.update C l (connection Γ (c l))) =
        K (Function.update C l (dot r n (c l)))+
          K (Function.update C l (matrix (G d) (C l))) := by
    have h₁ : matrix (G d) (C l) =
        J (Ward.logRadius b⁻¹ d) (C l)+matrix Γ (C l) := by
      funext i
      rw [hJ,Pi.add_apply,matrix_apply,matrix_apply,matrix_apply,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h₂ : connection Γ (c l) = dot r n (c l)+matrix Γ (C l) := rfl
    rw [h₁,h₂]
    refine (congrArg (_+·) (hK.add C l _ _)).trans (Eq.trans ?_ (congrArg (_+·) (hK.add C l _ _).symm))
    abel
  have hsum : Ward.approximation χ b⁻¹ (project r n) (connection Γ) J
      (mixed a M Y (lower a M ψ) q) (incoming a M Y (lower a M ψ) q) (pad r n u) d x c =
      Ward.regulated χ ((b⁻¹)^d) (incoming a M Y (lower a M ψ) q) (pad r n u) x C+
        ∑ l, (K (Function.update C l (dot r n (c l)))+
          K (Function.update C l (matrix (G d) (C l)))) := by
    rw [← sum_congr rfl fun l _ => hslot l,sum_add_distrib,← add_assoc]
    change Ward.regulated χ (Real.exp (Ward.logRadius b⁻¹ d)) _ (pad r n u) x C+_+_ = _
    rw [UniqueCFT.Rigidity.Ward.exp_logRadius hb]
    rfl
  have hreg := regulated_sum (a := a) (M := M) (u := u) (ψ := ψ) p Y hY h (w := w) hy t₀ d C ℓ hW
  have hmat : ∑ l, ℓ (K (Function.update C l (matrix (G d) (C l)))) =
      ∑ i : Fin q → (Fin r ⊕ Fin 2), part Y ψ G i x (weight ℓ C i) d := by
    simp only [part]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    refine (congrArg ℓ (move a M Y (lower a M ψ) x C l (G d))).trans ?_
    rw [map_sum]
    rfl
  rw [hsum,map_add,hreg,map_sum]
  simp only [map_add,sum_add_distrib]
  rw [hmat]
  ring

set_option maxHeartbeats 800000 in
theorem grid (hu : Moves a M w ψ u) (h : Available s) {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ)
    (hG : ∀ (i : Fin (q+1) → (Fin r ⊕ Fin 2)) {y : Fin (q+1) → Site}, Function.Injective y →
      ∀ (t₀ : ℕ) (l : Fin (q+1)), Resonates (fun k => Y (i k)) l y t₀ w ψ u χ
        (row Y ψ i (Grid.point (width m) t₀ (meshOf y)) G l))
    [Nontrivial (Fin (q+1))] (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    Ward.GridValue (width m) (separation (Fin (q+1))).region
      (fun x d => Ward.approximation χ b⁻¹ (project r n) (connection Γ) J
        (mixed a M Y (lower a M ψ) (q+1)) (incoming a M Y (lower a M ψ) (q+1)) (pad r n u) d x c)
      (fun x => jetDot n (mixed a M Y ψ (q+1) x c)) := by
  intro t₀ g hg l hl v₁ hv
  have hb := Smooth.base_one v
  have hb₁ : b⁻¹ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_lt_one.trans hb).le,inv_lt_one_of_one_lt₀ hb⟩
  let y : Fin (q+1) → Site := fun i k => g (i,k)
  let x := Grid.point (width m) t₀ (meshOf y)
  have hy : Function.Injective y := by
    have h₁ := (region_injective _).mp hg
    intro i j hij
    refine h₁ (funext fun k => ?_)
    exact congrArg (fun z : ℤ => (z:ℝ)/(width m:ℝ)^t₀) (congrFun hij k)
  let F (d : ℕ) := Ward.approximation χ b⁻¹ (project r n) (connection Γ) J
    (mixed a M Y (lower a M ψ) (q+1)) (incoming a M Y (lower a M ψ) (q+1)) (pad r n u) d x c
  change Tendsto (Ward.average l F) atTop (𝓝 v₁) at hv
  change jetDot n (mixed a M Y ψ (q+1) x c) = v₁
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  rw [map_sub,sub_eq_zero]
  let C := project r n ∘ c
  let D := ℓ (jetDot n (mixed a M Y ψ (q+1) x c))
  let U (i : Fin (q+1) → (Fin r ⊕ Fin 2)) (d : ℕ) := weight ℓ C i
    (RealJet.dot n (ψ (Smooth.kernel a M (fun l => Y (i l)) x)))-
      (cutIntegral p (fun l => Y (i l)) w ψ u χ x (weight ℓ C i) d+
        part Y ψ G i x (weight ℓ C i) d)
  have hU : Ward.Removable (Set.univ : Set Unit) b⁻¹ (∑ i, fun _ => U i) :=
    UniqueCFT.Rigidity.Ward.Removable.sum hb₁.1 fun i _ =>
      Axis.response p hu h hχ _ hy t₀ (weight ℓ C i) _ (hG i hy t₀)
  have hD : D = ∑ l, ℓ (mixed a M Y (lower a M ψ) (q+1) x (Function.update C l
      (dot r n (c l))))+∑ i, weight ℓ C i
        (RealJet.dot n (ψ (Smooth.kernel a M (fun l => Y (i l)) x))) := by
    refine (congrArg ℓ (differentiate a M Y ψ x c)).trans ?_
    rw [map_add,map_sum,map_sum]
    rfl
  have heq : ∀ᶠ d in atTop, D-ℓ (F d) = ∑ i, U i d := by
    filter_upwards [exterior_shielded hχ (meshOf_separated hy t₀) hb] with d hd
    have h₁ : ℓ (F d) = _ := approximation p Y hY hJ h hy t₀ d c ℓ hd
    rw [h₁,hD]
    simp only [U,sum_sub_distrib]
    ring
  have hsmall : Ward.Small (Set.univ : Set Unit) b⁻¹
      ((fun _ d => D-ℓ (F d))-∑ i, fun _ => U i) := by
    refine ⟨0,le_rfl,heq.mono fun d hd _ _ => ?_⟩
    have h₁ : ((fun _ d => D-ℓ (F d))-∑ i, fun _ => U i : Unit → ℕ → ℝ) () d = 0 := by
      simp only [Pi.sub_apply,Finset.sum_apply]
      rw [hd,sub_self]
    exact (norm_eq_zero.mpr h₁).le.trans_eq (zero_mul _).symm
  have hpart : Ward.FinitePart (Set.univ : Set Unit) (fun _ d => D-ℓ (F d)) 0 := by
    have h₁ := (hsmall.removable.add hU hb₁.1).part hb₁
    rwa [sub_add_cancel] at h₁
  have hleft : Ward.FinitePart (Set.univ : Set Unit) (fun _ d => ℓ (F d)) (fun _ => D) := by
    have h₁ := (UniqueCFT.Rigidity.Ward.FinitePart.const (Set.univ : Set Unit) (fun _ => D)).sub hpart
    convert h₁ using 1
    · funext t d
      simp only [Pi.sub_apply,sub_sub_cancel]
    · rw [sub_zero]
  have hright : Ward.FinitePart (Set.univ : Set Unit) (fun _ d => ℓ (F d)) (fun _ => ℓ v₁) := by
    refine ⟨l,hl,?_⟩
    have h₁ : Tendsto (fun k => ℓ (Ward.average l F k)) atTop (𝓝 (ℓ v₁)) :=
      ((LinearMap.toContinuousLinearMap ℓ).continuous.tendsto v₁).comp hv
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp h₁ ε hε] with k hk _ _
    rw [average_linear ℓ,dist_comm] at hk
    exact hk
  exact hleft.unique hright (Set.mem_univ ())

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
