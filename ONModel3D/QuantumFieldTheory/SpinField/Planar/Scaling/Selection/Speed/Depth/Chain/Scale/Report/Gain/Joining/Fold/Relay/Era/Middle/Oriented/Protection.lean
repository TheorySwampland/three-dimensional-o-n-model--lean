module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Room

/-! Protect both original axial references at the exact center of the signed segment. The offset is kept in the same orientation on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Filter Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {B C d m k M l j s N n : ℕ}
    {α W σ G H δ : ℝ} {x : X} {U : ℤ → Reference.Expansion ℕ A X}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ} {hb : Baseline U s (-(j:ℤ))}
    {t : F.Tone} {w : Contact.Words t} {R ρ : Spacing} {v : Site} {o : ℤ}
    (u : Segment F d j (C*j) l o)
local notation "S₁" => Relay.Layout.domain m (C*j)
variable {i : Index (Contact.marks b t j w)}
local notation "a₁" => (List.get (Contact.marks (F := F) b t j w) i : Signal.Mark)
local notation "z₁" => Prod.fst a₁
local notation "d₁" => Prod.fst (Prod.snd a₁)
local notation "r₁" => Relay.Layout.height R (Relay.Layout.level F.ratio u.entrance u.n)
local notation "A₁" => ((d₁:ℕ):ℝ)*exp (-σ*W)
local notation "L₁" => F.period^o * F.period^j

theorem protect_positive (h : Relay.Layout.Context K N (C*j) B u.n (z₁+v) R ρ F b α u.entrance)
    (ht : F.size t ≤ n*W) (hx : ‖x‖ ≤ 1) (hw : Ready α t j w)
    (he : Exterior K mark hb F b α n C k M σ W G δ H)
    (ha : z₁ ∈ S₁) (hp : z₁ + Survey.axis d₁ ∈ S₁)
    (h₀ : max A₁ L₁ ≤ ‖v‖)
    (h₁ : max A₁ L₁ ≤ ‖v-Survey.axis d₁‖) :
    Lag.Puncture.Middle.Double.Pair (S := S₁) hb K mark x a₁
      (z₁+Survey.axis d₁) ha hp (z₁+v) r₁ k C M (exp (G*W+δ*j)) H := by
  have h₃ : max A₁ L₁ ≤ ‖z₁+v-z₁‖ := by rwa [add_sub_cancel_left]
  have h₄ : max A₁ L₁ ≤ ‖z₁+v-(z₁+Survey.axis d₁)‖ := by rwa [add_sub_add_left_eq_sub]
  refine he t ht x hx w hw i (z₁+Survey.axis d₁) ?_ ha hp (z₁+v)
    ((le_max_left ..).trans h₃) ((le_max_left ..).trans h₄) r₁
    (u.clearance h ((le_max_right ..).trans h₃)) (u.clearance h ((le_max_right ..).trans h₄))
  rw [add_sub_cancel_left,Magnet.norm_axis]

theorem protect (h : Relay.Layout.Context K N (C*j) B u.n (z₁+v) R ρ F b α u.entrance)
    (ht : F.size t ≤ n*W) (hx : ‖x‖ ≤ 1) (hw : Ready α t j w)
    (he : Exterior K mark hb F b α n C k M σ W G δ H)
    (ha : z₁ ∈ S₁) (hp : z₁ + Survey.axis d₁ ∈ S₁) (hn : z₁ - Survey.axis d₁ ∈ S₁)
    (h₀ : max A₁ L₁ ≤ ‖v‖)
    (h₁ : max A₁ L₁ ≤ ‖v-Survey.axis d₁‖)
    (h₂ : max A₁ L₁ ≤ ‖Survey.axis d₁+v‖) :
    Lag.Puncture.Middle.Double.Pair (S := S₁) hb K mark x a₁
      (z₁+Survey.axis d₁) ha hp (z₁+v) r₁ k C M (exp (G*W+δ*j)) H ∧
    Lag.Puncture.Middle.Double.Pair (S := S₁) hb K mark x a₁
      (z₁-Survey.axis d₁) ha hn (z₁+v) r₁ k C M (exp (G*W+δ*j)) H := by
  have h₃ : max A₁ L₁ ≤ ‖z₁+v-z₁‖ := by rwa [add_sub_cancel_left]
  have h₅ : max A₁ L₁ ≤ ‖z₁+v-(z₁-Survey.axis d₁)‖ := by
    rwa [sub_eq_add_neg z₁,add_sub_add_left_eq_sub,sub_neg_eq_add,add_comm v]
  refine ⟨protect_positive (i := i) (v := v) u h ht hx hw he ha hp h₀ h₁,
    he t ht x hx w hw i (z₁-Survey.axis d₁) ?_ ha hn (z₁+v)
      ((le_max_left ..).trans h₃) ((le_max_left ..).trans h₅) r₁
      (u.clearance h ((le_max_right ..).trans h₃)) (u.clearance h ((le_max_right ..).trans h₅))⟩
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,Magnet.norm_axis]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
