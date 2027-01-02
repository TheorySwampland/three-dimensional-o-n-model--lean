module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Grade

/-! Use one frozen history for the analytic numerator on the full disk and for every smaller paid transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Acceleration.Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Finset Metric Turn.Draw.Local
open Acceleration.Scalar (Hull)
open Acceleration.Register (Packet)
open Shield.Final.Frozen (Row line)
open Translation.Packet (labels packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable (Y : Panel X₀ z g o hp curve M P D)
    (Z : Stack.Window (Start.Transfer.RealArc.sample X₀.F X₀.o η curve))
    {ρ ε : ℝ}


open Calibration.High.Interpret (Stamp)
variable {Ξ : Type*} {l : Filter Ξ} {x : Ξ → ℝ}
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hd : (width m:ℝ) = X₀.F.ratio.val^(a+n))
    (hx : Tendsto x l (𝓝[≠] 0))
    (hp₀ : ∀ᶠ i in l, ∃ p : Stamp X₀.h X₀.m.a X₀.o (curve (x i)), Mark.Similar p.L)

open Normalize (Restores)
open Translation.Packet (capacity)
open Reference
open Real (log)
variable [l.NeBot] {D₀ : ℕ} {κ₄ : ℝ}

open Recovery.Letter (Word)
open Monomial (conditioned)
open Translation.Packet (grid seedRegister)
open Translation.Attach (starts)
open Shield.Final.Fair (degree payment SlotIndex)
open Shield.Final.Direct (Exact Prefix Delivered)
open Normalize (total)
open Real (exp)
variable [MeasurableSpace A] [Nonempty A]
    (c : Inputs o) (base : Letters (Word A m))
    (J : ℕ → ∀ M : Finset Site, (↥M → Word A m) → Finset Site → ℝ →
      Finset SlotIndex → Shield.Final.Frozen.View X₀.F u r → ℝ)
    {b₀ L d₁ : ℝ} {d₀ : ℕ}

local notation "T₀" => Y.cut c base D₀ 1
local notation "G" => fun N => charged Y Z c (Translation.Tilt.zone (T₀ N)) (D₀*N)
local notation "ℓ₀" => Filter.map x l
local notation "C₁" => (exp (3*d₁)*(16*Y.costBound))
local notation "D₁" => (exp (3*d₁)*(2*((q^2)⁻¹/ρ)))

open Shield.Order (initialTable registerAt recorded)
open Shield.Final.Frozen (Measured Compatible)
local notation "tab" => fun N S w => initialTable Y c (D₀*N) (T₀ N) S ℓ₀ ε (J N S w)
local notation "vals" => fun N S w => registerAt Y c (D₀*N) (J N S w)

include h₀ ha hd hx hp₀ in
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 6144 in
theorem physical_funding (hε : 0 < ε) (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hs : ρ < Y.disk)
    (hκ₄ : 0 < κ₄) (hD : 0 < D₀)
    (hd₁ : 0 ≤ d₁) (hsmall : CanPrepare (Word A m) m H C₁ D₁ κ₄ D₀ ε)
    {δ₀ K : ℝ} (hδ : ε ≤ δ₀) (hT : ∀ N, (T₀ N).Disk δ₀ K)
    (hpay : ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ ε →
      exp (4*b₀*s₁*d₀) ≤ 2 ∧ exp (2*b₀*s₁) ≤ 3/2 ∧ L*s₁ ≤ 1/2)
    (htrial : ∀ p : ℕ, ∃ D₂ ≥ (0 : ℝ), ∃ R : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ j' : ℕ, 8*j' ≤ N → ∀ S ⊆ Translation.window j', S.card ≤ p →
      ∀ a₁, (∃ v, S ⊆ StatisticalMechanics.move v (Translation.window a₁)) →
      ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ ρ →
      exp (4*b₀*s₁*d₀) ≤ 2 → exp (2*b₀*s₁) ≤ 3/2 → L*s₁ ≤ 1/2 →
      ∀ w, ∀ W ∈ starts (grid (T₀ N).zone g.geometry.positive.le) (seedRegister m S) (T₀ N).zone,
        (∀ᶠ t : ℝ in ℓ₀, Measured X₀.F u r m H (domain m (D₀*N)) (S ∪ W) (D₀*N) (J N S w W t)) ∧
        (∀ᶠ t : ℝ in ℓ₀, Compatible g η (X₀.arc n (curve t)) (domain m (D₀*N)) (S ∪ W)
            (D₀*N) (J N S w W t)) ∧
        ∀ V, Prefix m H (domain m (D₀*N)) (D₀*N) (S ∪ W) V → ∃ Y₁ : ℂ → ℂ,
          Proxy.Seed.Extension ℓ₀ s₁ (degree V) (fun t => vals N S w W t V) Y₁ ∧
          (Delivered m H (domain m (D₀*N)) (D₀*N) (S ∪ W) V →
            ∀ t ∈ ball (0:ℂ) s₁, ‖Y₁ t‖ ≤
            D₂ * Translation.Packet.price (budget (Word A m) m H C₁ κ₄ D₂ R p) s₁ a₁ *
              (κ₄^W.card * (‖t‖^degree V * payment C₁ D₁ V)))) :
    Proxy.Funded m H (pin_table T₀ tab) T₀ G ε ∧
    ∀ p : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j' : ℕ, 8*j' ≤ N →
      ∀ S ⊆ Translation.window j', S.card ≤ p → ∀ w,
        Proxy.Seed.Selected m (domain m (D₀*N)) (D₀*N) (T₀ N) g.geometry.positive.le S ℓ₀ ε
          (vals N S w) := by
  have hu (N) : domain m (D₀*N) 1 = (T₀ N).zone := domain_zero m (D₀*N)
  obtain ⟨hp₁,hp₂,hp₃⟩ := hpay ε hε le_rfl
  have hsel : ∀ p : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j' : ℕ, 8*j' ≤ N →
      ∀ S ⊆ Translation.window j', S.card ≤ p → ∀ w,
        Proxy.Seed.Selected m (domain m (D₀*N)) (D₀*N) (T₀ N) g.geometry.positive.le S ℓ₀ ε
          (vals N S w) := by
    intro p
    obtain ⟨_,_,_,hR⟩ := htrial p
    filter_upwards [hR] with N hN j' hj' S hS hp w
    have hk := hN j' hj' S hS hp j' (Translation.centered j' hS) ε hε hr hp₁ hp₂ hp₃ w
    apply Proxy.Seed.select_extension
    intro W hw V hv
    obtain ⟨Y₁,hY,_⟩ := (hk W hw).2.2 V hv
    exact ⟨Y₁,hY⟩
  refine ⟨funded Y Z h₀ ha hd hx hp₀ c base tab hε he hr hs hκ₄ hD hd₁ hsmall hδ hT hpay ?_ ?_,hsel⟩
  · intro p
    filter_upwards [hsel p] with N hN j' hj' S hS hp w
    exact (hN j' hj' S hS hp w).analytic (hu N) hε le_rfl
  intro p
  obtain ⟨D₂,hD₂,R,hR⟩ := htrial p
  refine ⟨D₂,hD₂,R,?_⟩
  filter_upwards [hR,hsel p] with N hN hselected j' hj' S hS hp a₁ hmv s₁ hs₁ hs₁' ht₁ ht₂ ht₃ W hw w
  obtain ⟨hm,hc,hv⟩ := hN j' hj' S hS hp a₁ hmv s₁ hs₁ hs₁' ht₁ ht₂ ht₃ w W hw
  have hr₀ := recorded Y c (D₀*N) (ε := ε) (J := J N S w) hx h₀ ha (hu N)
    (hselected j' hj' S hS hp w) hw hm hc
  refine ⟨fun t => unpriced (tab N S w) t,vals N S w W,hr₀.1,hr₀.2,?_⟩
  intro V hV
  obtain ⟨Y₁,hY,hprice⟩ := hv V hV
  exact ⟨Y₁,hY.1,hY.2.1,fun t ht hfinal => hprice hfinal t ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
