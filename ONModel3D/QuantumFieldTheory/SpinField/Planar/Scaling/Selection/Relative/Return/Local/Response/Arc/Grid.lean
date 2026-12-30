module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Regulated
public import UniqueCFT.Analysis.Rigidity.Ward.GridPart

/-! At lattice points the derivative of a correlation with jet columns is the finite
part of the regulated correlation with one more insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior separation)
open UniqueCFT.Rigidity (Ward.approximation Ward.regulated Ward.logRadius Ward.GridValue Ward.FinitePart
  Ward.Removable Ward.Small Ward.average Ward.insert)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel Grid.point)

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

/-- The connection on columns: the derivative of the entries and the slope of the labels. -/
def columnSlope (r n : ℕ) (γ : Fin r → Fin r → Jet ℂ n) : (Fin r → Jet ℂ (n+1)) →L[ℝ] (Fin r → Jet ℂ n) :=
  columnDot r n+(columnMatrix γ).comp (columnProject r n)

theorem approximation_choice (h : Available s) {χ : Vector → ℝ} {γ : Fin r → Fin r → Jet ℂ n}
    {J : ℝ → (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n)}
    (hJ : ∀ d : ℕ, J (Ward.logRadius b⁻¹ d) = columnMatrix fun j i => slotMatrix w ψ γ d j i-γ j i)
    {y : Fin q → Site} (hy : Function.Injective y) (t₀ d : ℕ) (c : Fin q → Fin r → Jet ℂ (n+1))
    (ℓ : Dual ℝ (Jet ℂ n)) (hW : Shielded (exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d))
      (Grid.point (width m) t₀ (meshOf y))) :
    let x := Grid.point (width m) t₀ (meshOf y)
    ℓ (Ward.approximation χ b⁻¹ (columnProject r n) (columnSlope r n γ) J
      (arcKernel a M p w (lower a M ψ) q) (moreKernel a M p w (lower a M ψ) q) u d x c) =
      ∑ l, ℓ (arcKernel a M p w (lower a M ψ) q x (Function.update (columnProject r n ∘ c) l
        (columnDot r n (c l)))) +
      ∑ i : Fin q → Fin r, (cutIntegral p (fun l => neutral p w (i l)) w ψ u χ x
          (choice ℓ (columnProject r n ∘ c) i) d+
        slotPart p w ψ γ i x (choice ℓ (columnProject r n ∘ c) i) d) := by
  intro x
  have hb : (0:ℝ) < b⁻¹ := inv_pos.mpr (zero_lt_one.trans (Smooth.base_one v))
  let C := columnProject r n ∘ c
  let K := arcKernel a M p w (lower a M ψ) q x
  have hK := arc_slots a M p w (lower a M ψ) x
  have hslot (l : Fin q) : K (Function.update C l (J (Ward.logRadius b⁻¹ d) (C l)))+
      K (Function.update C l (columnSlope r n γ (c l))) =
        K (Function.update C l (columnDot r n (c l)))+
          K (Function.update C l (columnMatrix (slotMatrix w ψ γ d) (C l))) := by
    have h₁ : columnMatrix (slotMatrix w ψ γ d) (C l) =
        J (Ward.logRadius b⁻¹ d) (C l)+columnMatrix γ (C l) := by
      funext i
      rw [hJ,Pi.add_apply,columnMatrix_apply,columnMatrix_apply,columnMatrix_apply,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h₂ : columnSlope r n γ (c l) = columnDot r n (c l)+columnMatrix γ (C l) := rfl
    rw [h₁,h₂]
    refine (congrArg (_+·) (hK.add C l _ _)).trans (Eq.trans ?_ (congrArg (_+·) (hK.add C l _ _).symm))
    abel
  have hsum : Ward.approximation χ b⁻¹ (columnProject r n) (columnSlope r n γ) J
      (arcKernel a M p w (lower a M ψ) q) (moreKernel a M p w (lower a M ψ) q) u d x c =
      Ward.regulated χ ((b⁻¹)^d) (moreKernel a M p w (lower a M ψ) q) u x C+
        ∑ l, (K (Function.update C l (columnDot r n (c l)))+
          K (Function.update C l (columnMatrix (slotMatrix w ψ γ d) (C l)))) := by
    rw [← sum_congr rfl fun l _ => hslot l,sum_add_distrib,← add_assoc]
    change Ward.regulated χ (Real.exp (Ward.logRadius b⁻¹ d)) _ u x C+_+_ = _
    rw [UniqueCFT.Rigidity.Ward.exp_logRadius hb]
    rfl
  have hreg := regulated_choice (a := a) (M := M) (u := u) (ψ := ψ) p h (w := w) hy t₀ d C ℓ hW
  have hmat : ∑ l, ℓ (K (Function.update C l (columnMatrix (slotMatrix w ψ γ d) (C l)))) =
      ∑ i : Fin q → Fin r, slotPart p w ψ γ i x (choice ℓ C i) d := by
    simp only [slotPart]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    refine (congrArg ℓ (arc_matrix a M p w (lower a M ψ) x C l (slotMatrix w ψ γ d))).trans ?_
    rw [map_sum]
    rfl
  rw [hsum,map_add,hreg,map_sum]
  simp only [map_add,sum_add_distrib]
  rw [hmat]
  ring

omit p in
private theorem average_linear {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] (L : V₁ →ₗ[ℝ] V₂) (l : List ℝ) (x : ℕ → V₁) (k : ℕ) :
    L (Ward.average l x k) = Ward.average l (fun d => L (x d)) k := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    rw [UniqueCFT.Rigidity.Ward.average_cons,UniqueCFT.Rigidity.Ward.average_cons,ih]
    refine congrArg (fun x => Ward.average l x k) (funext fun d => ?_)
    simp only [Pi.smul_apply,UniqueCFT.Rigidity.Ward.difference_apply,map_smul,map_sub]

/-- The derivative of jets as a continuous map. -/
def jetDot (n : ℕ) : Jet ℂ (n+1) →L[ℝ] Jet ℂ n :=
  LinearMap.toContinuousLinearMap ((Jet.dot n).restrictScalars ℝ)

theorem arc_grid (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ)
    {J : ℝ → (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n)}
    (hJ : ∀ d : ℕ, J (Ward.logRadius b⁻¹ d) = columnMatrix fun j i => slotMatrix w ψ γ d j i-γ j i)
    [Nontrivial (Fin (q+1))] (c : Fin (q+1) → Fin r → Jet ℂ (n+1)) :
    Ward.GridValue (width m) (separation (Fin (q+1))).region
      (fun x d => Ward.approximation χ b⁻¹ (columnProject r n) (columnSlope r n γ) J
        (arcKernel a M p w (lower a M ψ) (q+1)) (moreKernel a M p w (lower a M ψ) (q+1)) u d x c)
      (fun x => jetDot n (arcKernel a M p w ψ (q+1) x c)) := by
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
  let F (d : ℕ) := Ward.approximation χ b⁻¹ (columnProject r n) (columnSlope r n γ) J
    (arcKernel a M p w (lower a M ψ) (q+1)) (moreKernel a M p w (lower a M ψ) (q+1)) u d x c
  change Tendsto (Ward.average l F) atTop (𝓝 v₁) at hv
  change jetDot n (arcKernel a M p w ψ (q+1) x c) = v₁
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  rw [map_sub,sub_eq_zero]
  let C := columnProject r n ∘ c
  let D := ℓ (jetDot n (arcKernel a M p w ψ (q+1) x c))
  let U (i : Fin (q+1) → Fin r) (d : ℕ) := choice ℓ C i
    (RealJet.dot n (ψ (kernel a M (fun l => neutral p w (i l)) x)))-
      (cutIntegral p (fun l => neutral p w (i l)) w ψ u χ x (choice ℓ C i) d+
        slotPart p w ψ γ i x (choice ℓ C i) d)
  have hU : Ward.Removable (Set.univ : Set Unit) b⁻¹ (∑ i, fun _ => U i) :=
    UniqueCFT.Rigidity.Ward.Removable.sum hb₁.1 fun i _ =>
      response_removable p hu h hν hS hf hQ hχ hγ i hy t₀ (choice ℓ C i)
  have hD : D = ∑ l, ℓ (arcKernel a M p w (lower a M ψ) (q+1) x (Function.update C l
      (columnDot r n (c l))))+∑ i, choice ℓ C i
        (RealJet.dot n (ψ (kernel a M (fun l => neutral p w (i l)) x))) := by
    refine (congrArg ℓ (arc_dot a M p w ψ x c)).trans ?_
    rw [map_add,map_sum,map_sum]
    rfl
  have heq : ∀ᶠ d in atTop, D-ℓ (F d) = ∑ i, U i d := by
    filter_upwards [exterior_shielded hχ (meshOf_separated hy t₀) hb] with d hd
    have h₁ : ℓ (F d) = _ := approximation_choice p h hJ hy t₀ d c ℓ hd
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
