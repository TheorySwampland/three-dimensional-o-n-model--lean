module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
public import UniqueCFT.Analysis.Rigidity.Ward.Reciprocity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Compact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Estimate

/-! The rows of a centered insertion next to one label converge, uniformly on compact
shells, to the smooth output kernel of two labels. -/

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

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated neutral insertionInput remainderInput outputKernel Grid.point pairSite)
open Pair (multiplySeries)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {T e : ℝ} {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

/-- The rows of a product with a second test at one site. -/
def legRow (V : Spectrum s T) (j : Band.EnergyIndex v T e) (N : ℕ) (x : Test) (u : Site) : Test →ₗ[R] R :=
  (rowAt V j N).comp ((multiplySeries x).comp (linear (S u)))

theorem point_pair (N : ℕ) (u : Site) :
    Grid.point (width m) N (pairSite u) = pairAt (Grid.point (width m) N u) := by
  funext i
  obtain ⟨i,k⟩ := i
  by_cases h : i = 0
  · simp only [Grid.point,pairSite,pairAt,h,ite_true,Int.cast_zero,zero_div]
  · simp only [Grid.point,pairSite,pairAt,h,ite_false]

theorem leg_group (V : Spectrum s T) (j : Band.EnergyIndex v T e) (N : ℕ) (f : Fin 2 → Test) (u : Site) :
    a.eval M (legRow V j N (f 0) u (f 1)) = V.entry a M j (((posterior s)^N)
      (Product.groupedSeries s (Product.indices 2) f (Smooth.sites (pairSite u)))) := by
  have hx : linear (S 0) (f 0) = f 0 := by
    apply Series.ext
    intro d
    rw [term_linear,Meet.Restart.Layer.shiftMap_zero,one_apply_eq_self]
  have hg : Product.groupedSeries s (Product.indices 2) f (Smooth.sites (pairSite u)) =
      blend (f 0) (linear (S u) (f 1)) := by
    rw [show Product.indices 2 = [0,1] by decide,Product.groupedSeries_cons,Product.groupedSeries_cons]
    rw [Smooth.sites_pair_zero,Smooth.sites_pair_one,hx]
    exact congrArg (blend (f 0)) (LocalTest.blend_unit _ v.estimates)
  rw [hg]
  rfl

/-- Two-point configurations with one point at the origin and one in a shell. -/
def band (η Λ : ℝ) : Set (Region 2) := pairAt '' {x : Vector | η ≤ ‖x‖ ∧ ‖x‖ ≤ Λ}

theorem pair_continuous : Continuous (pairAt : Vector → Region 2) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.1 = 0
  · simp only [pairAt,h,ite_true]
    exact continuous_const
  · simp only [pairAt,h,ite_false]
    exact continuous_apply _

theorem pair_region {x : Vector} (hx : x ≠ 0) : pairAt x ∈ separated 2 := by
  intro i j h
  have h₀ : Smooth.positions (pairAt x) 0 = 0 := rfl
  have h₁ : Smooth.positions (pairAt x) 1 = x := rfl
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hx (h₁.symm.trans (h.symm.trans h₀))).elim
  · exact (hx (h₁.symm.trans (h.trans h₀))).elim
  · rfl

theorem band_compact (η Λ : ℝ) : IsCompact (band η Λ) := by
  refine IsCompact.image ?_ pair_continuous
  have h₁ : IsCompact {x : Vector | ‖x‖ ≤ Λ} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:Vector) Λ
  exact h₁.inter_left (isClosed_le continuous_const continuous_norm)

theorem band_separated {η : ℝ} (hη : 0 < η) (Λ : ℝ) : band η Λ ⊆ separated 2 := by
  rintro _ ⟨x,hx,rfl⟩
  exact pair_region (norm_pos_iff.mp (hη.trans_le hx.1))

private theorem remainder_row (h : Available s) (V : Spectrum s T) (j : Band.EnergyIndex v T e)
    (P : Label s) (k : Fin r) (L : Dual ℝ B) {K : Set (Region 2)} (hK : IsCompact K)
    (hd : K ⊆ separated 2) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u : Site,
      Grid.point (width m) n (pairSite u) ∈ K →
        |L (a.eval M (legRow V j n (P.input n) u (remainderInput p w n k)))| ≤ ε n := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨γ,hγ₃,_,habove⟩ := Smooth.tail_above a M p w h
  let E := P.energy
  let Γ : Fin 2 → ℝ := ![E,γ]
  obtain ⟨T₁,hT₁⟩ := (Set.finite_range Γ).bddAbove
  obtain ⟨W⟩ := h.2 (max 3 T₁) (le_max_left ..)
  have hΓ (i) : Γ i ≤ max 3 T₁ := (hT₁ (Set.mem_range_self i)).trans (le_max_right ..)
  have hsum : ∑ i, Γ i = γ+E := by rw [Fin.sum_univ_two,add_comm]; rfl
  obtain ⟨d,R₀,hgeom⟩ := Smooth.depth (one_lt_two.trans v.wide) hK hd
  obtain ⟨N₁,l,i₁,hi₁,H,hH,h₁⟩ := Smooth.output_separated a M V h.1 W hΓ j L R₀ d
  obtain ⟨N₂,C₂,hC₂,h₂⟩ := Smooth.remainder_amount M p w l hi₁
  obtain ⟨N₃,C₃,hC₃,h₃⟩ := Smooth.batch_amount M (fun _ : Fin 1 => P) l i₁ hi₁
  let θ := b^(3-γ)
  have hθ₀ : 0 < θ := Real.rpow_pos_of_pos hb₀ _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  let c := b^(γ+E)
  have hc : 0 < c := Real.rpow_pos_of_pos hb₀ _
  refine ⟨fun n => H*C₂*C₃*c^d*((n+1:ℝ)^(N₁+N₂+N₃)*θ^n),power_decay _ hθ₀ hθ₁ _,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn u hu
  obtain ⟨hr,hs⟩ := hgeom n hn _ hu
  let f : Fin 2 → Test := ![P.input n,remainderInput p w n k]
  have hA (i) : W.Above a M (Γ i) (f i) := by
    fin_cases i
    · exact Smooth.batch_above a M W (fun _ : Fin 1 => P) n 0
    · exact Smooth.remainder_above a M p w W (habove W) n k
  have h₄ := h₁ (n-d) _ f hr hs hA
  rw [Nat.sub_add_cancel hn,← leg_group] at h₄
  refine h₄.trans ?_
  rw [Fin.prod_univ_two,hsum]
  have hrate : pathRate m (γ+E) N₁ (n-d) ≤ (n+1:ℝ)^N₁*(c^d*(c⁻¹)^n) := by
    have hp : (b^(-(γ+E)))^(n-d) = c^d*(c⁻¹)^n := by
      rw [Real.rpow_neg hb₀.le]
      change (c⁻¹)^(n-d) = _
      conv_rhs => rw [← Nat.sub_add_cancel hn,pow_add,mul_comm,mul_assoc,← mul_pow,
        inv_mul_cancel₀ hc.ne',one_pow,mul_one]
    rw [pathRate,hp]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le n d)) 1
  have h₅ : amount v M l i₁ (P.input n) ≤ C₃*((n+1:ℝ)^N₃*(b^E)^n) := by
    have h₆ := h₃ n
    rw [Fin.prod_univ_one,pathRate,neg_neg] at h₆
    have h₇ : Smooth.totalEnergy (fun _ : Fin 1 => P) = E := Fin.sum_univ_one _
    rw [h₇] at h₆
    exact h₆
  have hθ : c⁻¹*β*b^E = θ := by
    dsimp only [c,θ]
    rw [← Real.rpow_neg hb₀.le,← Real.rpow_add hb₀,← Real.rpow_add hb₀]
    congr 1
    ring
  have hprod := mul_le_mul h₅ (h₂ n k) (amount_nonneg ..) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hrate hH) hprod
    (mul_nonneg (amount_nonneg ..) (amount_nonneg ..)) (by positivity)).trans_eq ?_
  rw [← hθ,mul_pow,mul_pow,pow_add,pow_add]
  ring

theorem leg_compact (h : Available s) (V : Spectrum s T) (j : Band.EnergyIndex v T e)
    (P : Label s) (k : Fin r) (L : Dual ℝ B) {η : ℝ} (hη : 0 < η) (Λ : ℝ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u : Site,
      let x := Grid.point (width m) n u
      η ≤ ‖x‖ → ‖x‖ ≤ Λ → |L (a.eval M (legRow V j n (P.input n) u (insertionInput w n k)))-
        L (outputKernel a M V j ![P,neutral p w k] (pairAt x))| ≤ ε n := by
  have hb := Smooth.base_one v
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  have hi : Inner v := V₃.inside.low V₃.cutoff
  obtain ⟨ε,hε,h₁⟩ := remainder_row a M p w h V j P k L (band_compact η Λ) (band_separated hη Λ)
  obtain ⟨C,hC,h₂⟩ := Smooth.output_rapid a M V h j ![P,neutral p w k] L (band_compact η Λ)
    (band_separated hη Λ) 1
  refine ⟨fun n => ε n+C*(Smooth.Grid.mesh (width m) n)^1,?_,?_⟩
  · have hm := (Smooth.Grid.tendsto_mesh (by exact_mod_cast hb : 1 < width m)).const_mul C
    rw [mul_zero] at hm
    simpa only [pow_one,add_zero] using hε.add hm
  filter_upwards [h₁,h₂] with n h₁ h₂ u x hx hx'
  have hu : Grid.point (width m) n (pairSite u) ∈ band η Λ := by
    rw [point_pair]
    exact ⟨x,⟨hx,hx'⟩,rfl⟩
  have he : a.eval M (legRow V j n (P.input n) u (insertionInput w n k)) =
      Smooth.output a M V j ![P,neutral p w k] n (pairSite u) +
        a.eval M (legRow V j n (P.input n) u (remainderInput p w n k)) := by
    have h₃ : Smooth.output a M V j ![P,neutral p w k] n (pairSite u) =
        a.eval M (legRow V j n (P.input n) u ((neutral p w k).input n)) :=
      (leg_group a M V j n (Smooth.batch ![P,neutral p w k] n) u).symm
    rw [h₃,← map_add,← map_add]
    exact (Smooth.insertion_split a M p w hi n k).scalar _
  have hk := h₂ _ hu
  rw [point_pair,abs_sub_comm] at hk
  rw [he,map_add,add_sub_right_comm,add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₁ u hu) hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
