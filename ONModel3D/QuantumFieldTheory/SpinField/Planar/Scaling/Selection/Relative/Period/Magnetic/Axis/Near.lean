module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Limit

/-! Spectral expansion of the near response and finite-part extraction with a separate resonant level at each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}

section
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Letter.Packet.Field.Low (Outer Inner)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open NonGaussian (betaChi)
open Short.Spin (Seed label rotate vector)
open Band (EnergyIndex cut)
open Smooth (turn turnMatrix turn_entry neutral)
open Selection.Return.Local.Response

variable {a M} {n : ℕ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ : ℝ} {e : ℝ}
    (V : Spectrum s 3) (p : Seed v) (hu : Moves a M w ψ u)

local notation "D" => EnergyIndex v 3 Δ
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "J" => Jet ℂ n

open UniqueCFT.Rigidity.Ward (Order)

variable {V p} {α : ℝ} {t : MvPowerSeries (Fin r) ℝ}
include hu

set_option maxHeartbeats 1200000 in
theorem near_limit (hp : Short.Spin.Prepared a V p t α)
    {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (hχ : Cutoff χ ρ) {γ : J} (hγ : Slope V p w ψ u χ γ)
    (P : Fin (q+1) → Label s) (l : Fin (q+1)) (i₀ : Fin 2) (hP : P l = label V p i₀)
    (y : Fin (q+1) → Site) (hy : Function.Injective y) (t₀ : ℕ) (W : Spectrum s T) :
    ∃ Z : ℝ → ℕ → J, (∀ e ≠ Δ, ∃ k, Order (b^(Δ-e)) k (Z e)) ∧
      ∀ d ≥ t₀, Settles (fun k => ∑ e ∈ Band.levels v T, ∑ j : EnergyIndex v T e,
          nearJet a M (lower a M ψ) w u χ k (rowAt W j (k+d)) ((P l).input (k+d)) *
            Φ (bandValue W P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j))
        (motion ψ t γ d * Φ (kernel a M P (Smooth.Grid.point (width m) t₀ (meshOf y))) +
          ∑ e ∈ (Band.levels v T).erase Δ, Z e d) := by
  let pt := Smooth.Grid.point (width m) t₀ (meshOf y)
  let K (e : ℝ) (j : EnergyIndex v T e) : J :=
    Φ (kernel a M (Function.update P l (columnLabel W e j)) pt)
  have ht : constantCoeff t ≠ 0 := by
    rw [hp.base]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) _).ne'
  have hd₀ := hp.lower.trans hp.upper
  have ha := Short.Spin.advances a M V p hp.available hd₀ (a.eval M t) i₀ (hp.step M i₀)
  choose Γ hΓ using fun (e : ℝ) (j : EnergyIndex v T e) =>
    exists_near hp.available hν hS hf hQ (V.outside.low le_rfl) hu W (label V p i₀) hχ j
  let Z (e : ℝ) (d : ℕ) := ∑ j : EnergyIndex v T e, (∑ j',
    Φ (rowTransfer (a := a) (M := M) W e d j j') *
      (Φ (a.eval M (t⁻¹ ^ d)) * Γ e j')) * K e j
  refine ⟨Z,fun e _ => band_growth (ψ := ψ) hp.base W (Γ e) (K e),fun d hd => ?_⟩
  have hvalue (e : ℝ) (j : EnergyIndex v T e) : Settles (fun k =>
      Φ (bandValue W P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j)) (K e j) :=
    (deep_settles (a := a) (M := M) hp.available (Function.update P l (columnLabel W e j))
      hy hd).linear (Φ).toLinearMap
  let X (e : ℝ) (j : EnergyIndex v T e) := ∑ j',
    Φ (rowTransfer (a := a) (M := M) W e d j j') *
      (Φ (a.eval M (t⁻¹ ^ d)) * Γ e j' +
        RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d))) * Φ (W.entry a M j' ((label V p i₀).input 0)))
  have hnear (e : ℝ) (j : EnergyIndex v T e) : Settles (fun k =>
      nearJet a M (lower a M ψ) w u χ k (rowAt W j (k+d)) ((P l).input (k+d))) (X e j) := by
    rw [hP]
    exact settles_shift hu ha ht W hχ (hΓ e) d j
  have hsum := Settles.sum («J» := Band.levels v T) fun e _ => Settles.sum («J» := univ)
    fun j (_ : j ∈ univ) => (hnear e j).mul (hvalue e j)
  have hother (e : ℝ) (hne : e ≠ Δ) : ∑ j, X e j * K e j = Z e d := by
    refine sum_congr rfl fun j _ => congrArg (·*K e j) (sum_congr rfl fun j' _ =>
      congrArg (_*·) ?_)
    rw [Smooth.entry_distinct a M W (label V p i₀) hne,map_zero,mul_zero,add_zero]
  have hmain : ∑ j : EnergyIndex v T Δ, X Δ j * K Δ j = motion ψ t γ d * Φ (kernel a M P pt) := by
    have hG (j) : Γ Δ j = γ * Φ (W.entry a M j ((label V p i₀).input 0)) :=
      (hΓ Δ j).unique (hγ W j i₀)
    have hX (j : EnergyIndex v T Δ) :
        X Δ j = motion ψ t γ d * Φ (W.entry a M j ((label V p i₀).input 0)) := by
      simp only [X,hG]
      exact transport ha ht W j γ d
    have hK : Φ (kernel a M P pt) =
        ∑ j : EnergyIndex v T Δ, Φ (W.entry a M j ((label V p i₀).input 0)) * K Δ j := by
      have h₁ := congrArg Φ (kernel_slot hp.available P l W (label V p i₀)
        (hd₀.trans W.cutoff) hy t₀)
      have hP' : Function.update P l (label V p i₀) = P := by rw [← hP,Function.update_eq_self]
      rw [hP',map_sum] at h₁
      exact h₁.trans (sum_congr rfl fun j _ => map_mul _ _ _)
    simp only [hX,hK,mul_sum,mul_assoc]
  have hall : ∑ e ∈ Band.levels v T, ∑ j, X e j * K e j =
      ∑ j : EnergyIndex v T Δ, X Δ j * K Δ j + ∑ e ∈ (Band.levels v T).erase Δ, Z e d := by
    by_cases h₃ : Δ ∈ Band.levels v T
    · rw [← add_sum_erase _ _ h₃]
      exact congrArg (_+·) (sum_congr rfl fun e he' => hother e (ne_of_mem_erase he'))
    · have h₄ : ∑ j : EnergyIndex v T Δ, X Δ j * K Δ j = 0 :=
        sum_eq_zero fun j _ => (h₃ (Band.level_mem j)).elim
      rw [h₄,zero_add,erase_eq_of_notMem h₃]
      exact sum_congr rfl fun e he => hother e fun h => h₃ (h ▸ he)
  rw [hall,hmain] at hsum
  exact hsum

end

open Selection.Return.Local.Response
open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior)
open UniqueCFT.Rigidity.Ward (Order Small Removable)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral kernel Grid.point)
open Product (joint)

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

private theorem remove_bands {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {f : ℕ → V'} {β : ℝ} (hβ : 1 < β) {J : Type*} [Fintype J] {E : J → Finset ℝ} {δ : J → ℝ} (hE : ∀ i, δ i ∉ E i)
    {t : J → ℝ → ℕ → V'} (ht : ∀ l, ∀ e ∈ E l, ∃ k, Order (β^(δ l-e)) k (t l e)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ d in atTop, ‖f d-∑ l, ∑ e ∈ E l, t l e d‖ ≤ C*(β⁻¹)^d) :
    Removable (Set.univ : Set Unit) β⁻¹ (fun _ d => f d) := by
  have hβ₀ := zero_lt_one.trans hβ
  have hβ' : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ₀.le
  have h₁ : Removable (Set.univ : Set Unit) β⁻¹ (fun _ d => f d-∑ l, ∑ e ∈ E l, t l e d) :=
    Small.removable ⟨C,hC,h.mono fun d hd _ _ => hd⟩
  have h₂ : Removable (Set.univ : Set Unit) β⁻¹ (∑ l, ∑ e ∈ E l, fun (_ : Unit) => t l e) :=
    Removable.sum hβ' fun l _ => Removable.sum hβ' fun e he => by
      obtain ⟨k,hk⟩ := ht l e he
      refine Removable.channel (q := β^(δ l-e)) ?_ fun _ _ => hk
      intro hq
      have hz : δ l-e = 0 := (Real.rpow_right_inj hβ₀ hβ.ne').mp (hq.trans (Real.rpow_zero _).symm)
      exact hE l (by rwa [show δ l = e by linarith])
  have h₃ := h₁.add h₂ hβ'
  convert h₃ using 1
  funext x d
  simp only [Pi.add_apply,Finset.sum_apply,sub_add_cancel]

def Resonates (P : Fin (q+1) → Label s) (l : Fin (q+1)) (y : Fin (q+1) → Site)
    (t₀ : ℕ) (w : Letter.Period.Neutral s)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n)
    (χ : Vector → ℝ) (H : ℕ → Jet ℂ n) : Prop :=
  ∀ {T : ℝ} (V : Spectrum s T), ∃ t : ℝ → ℕ → Jet ℂ n,
    (∀ e ≠ (P l).energy, ∃ k, Order (b^((P l).energy-e)) k (t e)) ∧
    ∀ d ≥ t₀, Settles (fun k => ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
        nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) ((P l).input (k+d)) *
          (lower a M ψ (bandValue V P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j)).val)
      (H d + ∑ e ∈ (Band.levels v T).erase (P l).energy, t e d)

set_option maxHeartbeats 1200000 in
theorem response (hu : Moves a M w ψ u) (h : Available s) {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ) (P : Fin (q+1) → Label s)
    {y : Fin (q+1) → Site} (hy : Function.Injective y) (t₀ : ℕ) (ℓ : Dual ℝ (Jet ℂ n))
    (H : Fin (q+1) → ℕ → Jet ℂ n) (hH : ∀ l, Resonates P l y t₀ w ψ u χ (H l)) :
    let c := Grid.point (width m) t₀ (meshOf y)
    Removable (Set.univ : Set Unit) b⁻¹ (fun _ d => ℓ (RealJet.dot n (ψ (kernel a M P c))) -
      (cutIntegral p P w ψ u χ c ℓ d+∑ l, ℓ (H l d))) := by
  intro c
  have hb := Smooth.base_one v
  let L (j : Fin r) := weigh a M (lower a M ψ) ℓ (u j)
  choose T₁ hT₁ using fun l => slot_error (a := a) (M := M) h p (hu.balanced ℓ) P l y hy t₀ hχ
  obtain ⟨T₂,hT₂⟩ := (Set.finite_range T₁).bddAbove
  let T := max 3 T₂
  obtain ⟨V⟩ := h.2 T (le_max_left _ _)
  choose C hC N hN using fun l => hT₁ l T ((hT₂ (Set.mem_range_self l)).trans (le_max_right _ _)) V
  choose t ht hlim using fun l => hH l V
  let E (l) := (Band.levels v T).erase (P l).energy
  refine remove_bands hb (E := E) (δ := fun l => (P l).energy) (fun _ => notMem_erase _ _) (t := fun l e d => ℓ (t l e d))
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
  have hG (l) : Tendsto (G l) atTop (𝓝 (ℓ (H l d+∑ e ∈ E l, t l e d))) :=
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
  simp only [map_add,map_sum,sum_add_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
