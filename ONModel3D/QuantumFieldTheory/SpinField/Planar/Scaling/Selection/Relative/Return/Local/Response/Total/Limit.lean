module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Near
public import UniqueCFT.Analysis.Rigidity.Ward.FinitePart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit

/-! The derivative of a correlation of neutral labels along an arc is the finite part
of its cut integral and one matrix at every label, as the cutoff radius shrinks. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior)
open UniqueCFT.Rigidity.Ward (Order Small Removable)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral kernel Grid.point)
open Product (joint)

variable {a M} {T : ℝ} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

/-- The integral of one more insertion outside the balls around the labels. -/
def cutIntegral (P : Fin q → Label s) (w : Letter.Period.Neutral s)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n)
    (χ : Vector → ℝ) (c : Smooth.Region q) (ℓ : Dual ℝ (Jet ℂ n)) (d : ℕ) : ℝ :=
  ∫ x, exterior χ c ((b⁻¹)^d) x * ∑ j, weigh a M (lower a M ψ) ℓ (u j)
    (kernel a M (Fin.cons (neutral p w j) P) (front x c))

/-- The matrix of the insertion inside the balls, one label at a time. -/
def slotPart (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (γ : Fin r → Fin r → Jet ℂ n) (i : Fin q → Fin r) (c : Smooth.Region q)
    (ℓ : Dual ℝ (Jet ℂ n)) (d : ℕ) : ℝ :=
  ∑ l, ℓ (∑ j, slotMatrix w ψ γ d j (i l) * (lower a M ψ (kernel a M
    (Function.update (fun l => neutral p w (i l)) l (neutral p w j)) c)).val)

private theorem order_linear {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] (L : V₁ →ₗ[ℝ] V₂) {q : ℝ} {k : ℕ} {x : ℕ → V₁} (h : Order q k x) :
    Order q k (fun d => L (x d)) := by
  induction k generalizing x with
  | zero =>
    rw [Order.zero.mp h]
    exact Order.zero.mpr (funext fun _ => map_zero L)
  | succ k ih =>
    have h₁ := ih (UniqueCFT.Rigidity.Ward.Order.succ.mp h)
    refine UniqueCFT.Rigidity.Ward.Order.succ.mpr (Eq.subst (motive := fun x => Order q k x) (funext fun d => ?_) h₁)
    rw [UniqueCFT.Rigidity.Ward.difference_apply,UniqueCFT.Rigidity.Ward.difference_apply,map_sub,map_smul]

private theorem removable_error {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {f : ℕ → V'} {β : ℝ} (hβ : 1 < β) {J : Type*} [Fintype J] {E : Finset ℝ} (hE : 3 ∉ E)
    {t : J → ℝ → ℕ → V'} (ht : ∀ l, ∀ e ∈ E, ∃ k, Order (β^(3-e)) k (t l e)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ d in atTop, ‖f d-∑ l, ∑ e ∈ E, t l e d‖ ≤ C*(β⁻¹)^d) :
    Removable (Set.univ : Set Unit) β⁻¹ (fun _ d => f d) := by
  have hβ₀ := zero_lt_one.trans hβ
  have hβ' : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ₀.le
  have h₁ : Removable (Set.univ : Set Unit) β⁻¹ (fun _ d => f d-∑ l, ∑ e ∈ E, t l e d) :=
    Small.removable ⟨C,hC,h.mono fun d hd _ _ => hd⟩
  have h₂ : Removable (Set.univ : Set Unit) β⁻¹ (∑ l, ∑ e ∈ E, fun (_ : Unit) => t l e) :=
    Removable.sum hβ' fun l _ => Removable.sum hβ' fun e he => by
      obtain ⟨k,hk⟩ := ht l e he
      refine Removable.channel (q := β^(3-e)) ?_ fun _ _ => hk
      intro hq
      have hz : (3:ℝ)-e = 0 := (Real.rpow_right_inj hβ₀ hβ.ne').mp (hq.trans (Real.rpow_zero _).symm)
      exact hE (by rwa [show (3:ℝ) = e by linarith])
  have h₃ := h₁.add h₂ hβ'
  convert h₃ using 1
  funext x d
  simp only [Pi.add_apply,Finset.sum_apply,sub_add_cancel]

private theorem near_values {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (V : Spectrum s T) (P : Fin (q+1) → Label s) (l : Fin (q+1)) (N k : ℕ) (Y : Fin (q+1) → Site)
    (ℓ : Dual ℝ (Jet ℂ n)) :
    ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
      near a M w (fun i => (weigh a M (lower a M ψ) ℓ (u i)).comp (LinearMap.mulRight ℝ
        (bandValue (a := a) (M := M) V P l N Y e j))) χ k (rowAt V j N) ((P l).input N) =
      ℓ (∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
        nearJet a M (lower a M ψ) w u χ k (rowAt V j N) ((P l).input N) *
          (lower a M ψ (bandValue V P l N Y e j)).val) := by
  simp only [map_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  let g := bandValue (a := a) (M := M) V P l N Y e j
  let ℓ' : Dual ℝ (Jet ℂ n) := ℓ.comp (LinearMap.mulRight ℝ (lower a M ψ g).val)
  have h := nearJet_apply (a := a) (M := M) (φ := lower a M ψ) (w := w) (u := u) hχ k
    (rowAt V j N) ((P l).input N) ℓ'
  refine Eq.trans ?_ h.symm
  congr 1
  funext i
  refine LinearMap.ext fun x => ?_
  change ℓ (u i*(lower a M ψ (x*g)).val) = ℓ (u i*(lower a M ψ x).val*(lower a M ψ g).val)
  refine congrArg ℓ ?_
  rw [_root_.map_mul (lower a M ψ) x g,mul_assoc]
  rfl

set_option maxHeartbeats 1200000 in
theorem response_removable (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (i : Fin (q+1) → Fin r)
    {y : Fin (q+1) → Site} (hy : Function.Injective y) (t₀ : ℕ) (ℓ : Dual ℝ (Jet ℂ n)) :
    let P := fun l => neutral p w (i l)
    let c := Grid.point (width m) t₀ (meshOf y)
    Removable (Set.univ : Set Unit) b⁻¹ (fun _ d => ℓ (RealJet.dot n (ψ (kernel a M P c))) -
      (cutIntegral p P w ψ u χ c ℓ d+slotPart p w ψ γ i c ℓ d)) := by
  intro P c
  have hb := Smooth.base_one v
  let L (j : Fin r) := weigh a M (lower a M ψ) ℓ (u j)
  choose T₁ hT₁ using fun l => slot_error (a := a) (M := M) h p (hu.balanced ℓ) P l y hy t₀ hχ
  obtain ⟨T₂,hT₂⟩ := (Set.finite_range T₁).bddAbove
  let T := max 3 T₂
  obtain ⟨V⟩ := h.2 T (le_max_left _ _)
  choose C hC N hN using fun l => hT₁ l T ((hT₂ (Set.mem_range_self l)).trans (le_max_right _ _)) V
  choose t ht hlim using fun l => near_slope p hu h hν hS hf hQ hχ hγ P l (i l) rfl y hy t₀ V
  let E := (Band.levels v T).erase 3
  refine removable_error hb (E := E) (notMem_erase _ _) (t := fun l e d => ℓ (t l e d))
    (fun l e he => ?_) (C := ∑ l, C l) (sum_nonneg fun l _ => hC l) ?_
  · obtain ⟨k,hk⟩ := ht l e (ne_of_mem_erase he)
    exact ⟨k,order_linear ℓ hk⟩
  filter_upwards [exterior_shielded hχ (meshOf_separated hy t₀) hb,eventually_ge_atTop t₀,
    eventually_all.mpr fun l => eventually_ge_atTop (N l)] with d hW hd hNd
  let W := exterior χ c ((b⁻¹)^d)
  let Y (k : ℕ) := behind m t₀ y (k+d)
  let F (k : ℕ) := ℓ (RealJet.dot n (ψ (joint a M (Smooth.batch P (k+d)) (Y k))))
  let A₀ (k : ℕ) := (b^(3*(k+d)))⁻¹ * ∑' x : Site, W (Grid.point (width m) (k+d) x)*
    ∑ j, L j (frontReading a M w P t₀ y (k+d) j x)
  let D (l : Fin (q+1)) (k : ℕ) := near a M w L χ k (slotMap P l (k+d) (Y k)) ((P l).input (k+d))
  let G (l : Fin (q+1)) (k : ℕ) := ℓ (∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
    nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) ((P l).input (k+d)) *
      (lower a M ψ (bandValue V P l (k+d) (Y k) e j)).val)
  have hF : Tendsto F atTop (𝓝 (ℓ (RealJet.dot n (ψ (kernel a M P c))))) :=
    deep_settles (a := a) (M := M) h P hy hd ((ℓ.comp (RealJet.dot n)).comp ψ.toLinearMap)
  have hA : Tendsto A₀ atTop (𝓝 (cutIntegral p P w ψ u χ c ℓ d)) :=
    (far_total a M p w h P hy t₀ L hW).comp (tendsto_add_atTop_nat d)
  have hG (l) : Tendsto (G l) atTop (𝓝 (ℓ (∑ j, slotMatrix w ψ γ d j (i l) *
      (lower a M ψ (kernel a M (Function.update P l (neutral p w j)) c)).val+∑ e ∈ E, t l e d))) :=
    hlim l d hd ℓ
  have hsplit (k : ℕ) : F k = A₀ k+∑ l, D l k :=
    total_split hu hχ P y rfl (hd.trans (Nat.le_add_left d k)) ℓ
  have herror (k : ℕ) : |F k-A₀ k-∑ l, G l k| ≤ (∑ l, C l)*(b⁻¹)^d := by
    rw [hsplit,add_sub_cancel_left,← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
    have h₂ := near_values (a := a) (M := M) (w := w) (u := u) (ψ := ψ) hχ V P l (k+d) k (Y k) ℓ
    exact (congrArg (fun x => |D l k-x|) h₂.symm).le.trans (hN l d (hNd l) k)
  have htotal := ((hF.sub hA).sub (tendsto_finsetSum univ fun l _ => hG l)).abs
  have hle := le_of_tendsto htotal (.of_forall herror)
  rw [Real.norm_eq_abs]
  refine le_of_eq_of_le (congrArg _ ?_) hle
  simp only [map_add,map_sum,sum_add_distrib,slotPart]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
