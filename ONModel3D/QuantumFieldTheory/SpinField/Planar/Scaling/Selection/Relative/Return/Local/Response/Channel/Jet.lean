module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Relabel

/-! The insertion of a column near one label of a correlation is a sum over output levels
with jets as coefficients, up to a bounded rest. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions columnLabel neutral kernel)

variable {q : ℕ} {T : ℝ}

theorem common_lower {I : Type*} [Finite I] {f : I → ℝ} (h : ∀ i, 0 < f i) :
    ∃ ε > (0:ℝ), ∀ i, ε ≤ f i := by
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε ∈ Set.Ioc 0 (f i) :=
    eventually_all.mpr fun i => Ioc_mem_nhdsGT (h i)
  obtain ⟨ε,h₂,h₃⟩ := (h₁.and self_mem_nhdsWithin).exists
  exact ⟨ε,h₃,fun i => (h₂ i).2⟩

theorem near_separated (i : Fin q) {K : Set (Region q)} (hK : IsCompact K) (hd : K ⊆ separated q) :
    ∃ ε > (0:ℝ), ∀ x ∈ K, ∀ z : Vector, 0 < ‖z‖ → ‖z‖ < ε → front (positions x i+z) x ∈ separated (q+1) := by
  have hp (k : Fin q) : ∃ δ > (0:ℝ), k ≠ i → ∀ x ∈ K, δ ≤ ‖positions x i-positions x k‖ := by
    by_cases hk : k = i
    · exact ⟨1,one_pos,fun h => (h hk).elim⟩
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1,one_pos,fun _ x hx => hx.elim⟩
    have hc : ContinuousOn (fun x : Region q => ‖positions x i-positions x k‖) K :=
      ((Smooth.continuous_positions i).sub (Smooth.continuous_positions k)).norm.continuousOn
    obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne hc
    exact ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hk (hd hx h).symm),fun _ y hy => hm hy⟩
  choose δ hδ hδ' using hp
  obtain ⟨ε,hε,hε'⟩ := common_lower hδ
  refine ⟨ε,hε,fun x hx z hz hzε => front_separated (hd hx) fun k hk => ?_⟩
  by_cases hki : k = i
  · subst k
    exact (norm_pos_iff.mp hz) (add_eq_left.mp hk)
  · have h₁ := hδ' k hki x hx
    have h₂ : positions x i-positions x k = -z := by rw [← hk]; abel
    rw [h₂,norm_neg] at h₁
    exact absurd (hzε.trans_le (hε' k)) (not_lt_of_ge h₁)

private theorem basis_bound {V₁ E : Type*} [AddCommGroup V₁] [Module ℝ V₁] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Type*} [Fintype I] (e : Basis I ℝ V₁) (F : V₁ →ₗ[ℝ] E) (y : V₁) :
    ‖F y‖ ≤ ∑ j, |e.coord j y| * ‖F (e j)‖ := by
  have h : F y = ∑ j, e.coord j y • F (e j) := by
    conv_lhs => rw [← e.sum_repr y,map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  rw [h]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [norm_smul,Real.norm_eq_abs])

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private def term₀ (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (u : Fin r → Jet ℂ n)
    (c : Fin q → Fin r → Jet ℂ n) (k : Fin q → Fin r) (l : Fin r) :
    QuotientRing (Fin r) a.drift M →ₗ[ℝ] Jet ℂ n :=
  (LinearMap.mulLeft ℝ ((∏ i, c i (k i))*u l)).comp (Pair.jetRead a M φ).toLinearMap

theorem arc_cons (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (u : Fin r → Jet ℂ n)
    (c : Fin q → Fin r → Jet ℂ n) (x : Region (q+1)) : arcKernel a M p w φ (q+1) x (Fin.cons u c) =
      ∑ k : Fin q → Fin r, ∑ l, (∏ i, c i (k i))*u l*(φ (kernel a M
        (Fin.cons (neutral p w l) fun i => neutral p w (k i)) x)).val := by
  rw [arcKernel,sum_comm,← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (q+1) => Fin r) _ _ fun i => ?_).symm
  obtain ⟨l,k⟩ := i
  rw [Fin.prod_univ_succ]
  have hl : (fun i => neutral p w (Fin.consEquiv (fun _ : Fin (q+1) => Fin r) (l,k) i)) =
      Fin.cons (neutral p w l) fun i => neutral p w (k i) := by
    funext i
    exact Fin.cases rfl (fun i => rfl) i
  rw [hl]
  change (∏ i, c i (k i))*u l*_ = u l*(∏ i, c i (k i))*_
  rw [mul_comm (u l)]

/-- The rows that an insertion produces from the column of one label. -/
def levelRow (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n)
    (V : Spectrum s T) (e : ℝ) (z : Vector) (y : Fin r → Jet ℂ n) (j : Band.EnergyIndex v T e) : Jet ℂ n :=
  ∑ l, y l*legJet p w ψ u V j (neutral p w l) z

theorem level_sum (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n)
    (V : Spectrum s T) (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1)) (x : Region (q+1)) (z : Vector) :
    ∑ k : Fin (q+1) → Fin r, ∑ l, (∏ i, c i (k i))*u l*(lower a M ψ (pairExpansion a M V
      (fun i => neutral p w (k i)) (neutral p w l) i x z)).val =
        ∑ e ∈ Band.levels v T, slotRows p w (lower a M ψ) V e x c i (levelRow p w ψ u V e z (c i)) := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have h₁ (e : ℝ) := (slotRows_table p w (lower a M ψ) V x c i
    fun l (j : Band.EnergyIndex v T e) => c i l*legJet p w ψ u V j (neutral p w l) z)
  have h₂ : ∑ e ∈ Band.levels v T, slotRows p w (lower a M ψ) V e x c i (levelRow p w ψ u V e z (c i)) =
      ∑ e ∈ Band.levels v T, ∑ k : Fin (q+1) → Fin r, (∏ l ∈ univ \ {i}, c l (k l))*
        ∑ j : Band.EnergyIndex v T e, (c i (k i)*legJet p w ψ u V j (neutral p w (k i)) z)*
          (lower a M ψ (kernel a M (Function.update (fun l => neutral p w (k l)) i
            (columnLabel V e j)) x)).val := sum_congr rfl fun e _ => (h₁ e).symm
  rw [h₂,sum_comm (s := Band.levels v T)]
  refine sum_congr rfl fun k _ => ?_
  have h₃ : ∏ l, c l (k l) = c i (k i)*∏ l ∈ univ \ {i}, c l (k l) := by
    rw [← mul_prod_erase univ (fun l => c l (k l)) (mem_univ i),← sdiff_singleton_eq_erase]
  change ∑ l, (∏ i, c i (k i))*u l*Φ (∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, _) = _
  simp only [map_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [legJet,mul_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [h₃,map_mul]
  change c i (k i)*_*u l*(Φ _*Φ _) = _*(c i (k i)*(u l*Φ _)*Φ _)
  ring

theorem jet_expansion (h : Available s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1)) {K : Set (Region (q+1))}
    (hK : IsCompact K) (hd : K ⊆ separated (q+1)) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T,
      ∃ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ z : Vector, 0 < ‖z‖ → ‖z‖ < ε →
        ‖arcKernel a M p w (lower a M ψ) (q+1+1) (front (positions x i+z) x) (Fin.cons u c)-
          ∑ e ∈ Band.levels v T, slotRows p w (lower a M ψ) V e x c i (levelRow p w ψ u V e z (c i))‖ ≤ C := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let b₁ := finBasis ℝ B
  let P (k : Fin (q+1) → Fin r) (i : Fin (q+1)) := neutral p w (k i)
  choose T₁ hT₁ using fun (y : (Fin (q+1) → Fin r) × Fin r × Fin (finrank ℝ B)) =>
    kernel_expansion a M h (P y.1) (neutral p w y.2.1) i (b₁.coord y.2.2) hK hd
  obtain ⟨T₀,hT₀⟩ := (Set.finite_range T₁).bddAbove
  refine ⟨T₀,fun T hT V => ?_⟩
  choose ε hε C hC hb using fun y => hT₁ y T ((hT₀ (Set.mem_range_self y)).trans hT) V
  obtain ⟨ε₀,hε₀,hε'⟩ := common_lower hε
  let F (k : Fin (q+1) → Fin r) (l : Fin r) := term₀ (lower a M ψ) u c k l
  refine ⟨ε₀,hε₀,∑ k, ∑ l, ∑ j, C (k,l,j)*‖F k l (b₁ j)‖,sum_nonneg fun k _ => sum_nonneg fun l _ =>
    sum_nonneg fun j _ => mul_nonneg (hC _) (norm_nonneg _),fun x hx z hz hzε => ?_⟩
  rw [arc_cons,← level_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  let y := kernel a M (Fin.cons (neutral p w l) (P k)) (front (positions x i+z) x)-
    pairExpansion a M V (P k) (neutral p w l) i x z
  have hy : F k l y = _ := map_sub (F k l) _ _
  refine (congrArg norm hy.symm).le.trans ((basis_bound b₁ (F k l) y).trans (sum_le_sum fun j _ => ?_))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h₁ := (hb (k,l,j) x hx z hz (hzε.trans_le (hε' _))).2
  rwa [← map_sub] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
