module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.EnlargeCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single translated plane at the origin supplies the clean cost
of every top mark in the smaller window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine child index_iff)
open Layer (Pixel)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Real (exp)
variable {m n ℓ v R C : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {u : Query L n ℓ 0 v R o}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {b : U → B} {s : List (History.Stage (Word B m × U))}
    {ρ : Tier.Route B (Word B m)} {J₀ : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    (rw₀ : Rows L B) (t : Balance.Track B ρ J₀ b G)
    (p : Prices L B) (hξ : IsFreeBoundaryState betaChi ξ)
    {κ η ε : ℝ} {q : Reference.Letters B} {P : Recovery.Letter.Sensor B 0 ℓ}

local notation "trial" => (rw₀.volume t p hξ)

theorem slot_in (u : Query L n ℓ 0 v R o) :
    StatisticalMechanics.move (L.slot (source u.val)) (box R) ⊆ box (cube o v R) := by
  intro x hx
  have hu := u.property.2
  rw [point,Nat.eq_zero_of_le_zero u.property.1,size_self,scope,sub_self,mul_zero,add_zero] at hu
  have hh := dist_triangle (Shield.Lattice.axis 1 x) (Shield.Lattice.axis 1 (L.slot (source u.val))) o
  rw [axis_dist zero_lt_one,one_mul,dist_comm (Shield.Lattice.axis 1 (L.slot (source u.val))) o] at hh
  have ht := dist_triangle (Shield.Lattice.axis 1 x) o 0
  rw [axis_norm zero_lt_one,one_mul] at ht
  apply Critical.mem_box_norm.mpr
  refine le_trans ?_ (Nat.le_ceil _)
  unfold Shield.Lattice.reach
  linarith only [hu,hh,ht,Nat.cast_nonneg (α := ℝ) R,
    Stress.Fixed.Gap.Screen.Grid.mem_move_box.mp hx]

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem exact_read (h : Extract.Plane rw₀ P 0 C)
    (hl : box (Joining.Experiment.reach m 0 C) ⊆ L.leaf)
    (η : SpinConfiguration 2) (i : ↥(box (Joining.Experiment.reach m 1 C))) :
    rw₀.sensor (pixelSite hl i).1 (pixelSite hl i).2 (LayerBridge.Exterior.read L.region η) =
      P.read η i.val := by
  let z := pixelSite hl i
  let j : ↥(box C) := ⟨z.1.val,index_iff.mpr i.property⟩
  have he : Extract.place h.room j = z.1 := Subtype.ext (zero_add _)
  have hv : Seed.Reading.shift m ℓ 0 η = η := by
    funext x
    simp [Seed.Reading.shift,StatisticalMechanics.shift,Stress.Fixed.Construction.Mesh.Root.Block.center]
  have ht : child m j.val z.2 = i.val := pixelSite_slot hl i
  have hx := h.inner j z.2 η
  rw [he,hv,ht] at hx
  exact hx

set_option maxHeartbeats 900000 in
theorem terminal (g : Scene L ℓ 0 v R o σ)
    (h : Extract.Plane rw₀ P 0 (cube o v R)) (hp : Reported ξ q P κ η)
    (hc : Clean ξ η R ε) (J : Raw.Evidence (L.State B U))
    (u : Query L s.length ℓ 0 v R o) :
    (∫ x, ((spots g J (initial σ J) u).probe σ b s (trial).base).hit (theta R) x
      ∂(trial).base.law) ≤ ε := by
  have hl : box (Joining.Experiment.reach m 0 (cube o v R)) ⊆ L.leaf := by
    intro z hz
    simpa only [zero_add] using h.room z hz
  obtain ⟨a,A,c,ha,hA,he,hr⟩ := hc
  exact (local_price rw₀ t p hξ g u J ((by decide : 16 ≤ 100).trans g.big) (pixelSite hl)
    (pixelSite_slot hl) (pixelSite_inj hl) (exact_read rw₀ h hl)
    ((slot_in u).trans (Critical.Cut.box_subset (Joining.Experiment.reach_enlarges ..)))
    ha hA hp he (by have := g.large; unfold theta; positivity)).trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! The depth cutoff here has no initial count. It is the same
finite table estimate with the pivot at one. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Filter Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Joining.Experiment (Pixels)
open Joining.Experiment.Reading (InnerLimit)
open Frontier.Letter.Physical (frames shadows)
open Frontier.Letter.Physical.TreeLaw (Rules charts chartPrice topRule areas samples privateRows)
open Frontier.Letter.Physical.Window (region bridge chosen)
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ} {j N a : ℕ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ξ m s.length η χ c}

variable (p₀ : ℕ → Pixels B) (σ₀ : SpinConfiguration 2) (h₀ : T₀.Disk δ' D₀)
    (ht : |t'| < δ') (depth : ℕ → ℕ) (K : Rules B m)

local notation "L₀" => charts T₀ R N
local notation "areas₀" => areas p₀ R depth T₀
local notation "sample₀" => samples p₀ σ₀ h₀ ht R N depth

set_option maxHeartbeats 1300000 in
theorem fund (hξ : IsFreeBoundaryState betaChi ξ) (τ : Balance.Track B ρ J b G)
    (g : Menu ξ m s.length η χ c)
    (hd : Tendsto depth atTop atTop)
    (hp : InnerLimit ξ Q sample₀ ρ.kernel U₀ ((L₀).grow (j+1)).leaf j)
    (hf : ∀ x, Tendsto (fun i => (sample₀ i).moment ξ ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T₀.base (L₀).leaf x)))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w y, κ ≤ (ρ.kernel w).mass y)
    (hb : (3:ℝ)^(T₀.zone ∪ box R).card ≤ c * exp a)
    (hj : 2*g.width*a+g.d ≤ j)
    (hw : ∀ᶠ l in atTop, lower (s := s) g ρ.kernel h₀ ht R N U₀ Q (depth l)
      j a v o (areas₀ l)) :
    ∀ᶠ l in atTop, Compared (s := s) g (privateRows p₀ σ₀ h₀ ht R N depth ρ.kernel K l)
      τ (chartPrice h₀ ht R N) hξ (depth l) v o := by
  have hm := Frontier.Letter.Physical.TreeLaw.common_marginal p₀ σ₀ h₀ ht R N depth K τ hd hp hf
  have hx := Frontier.Letter.Physical.TreeLaw.supply p₀ σ₀ h₀ ht R N depth K
    (R₁ := (g.R:ℝ)) (r₀ := g.r₀) (s := s)
    (d := g.d) hξ τ hd hp g.cost g.error_pos g.leakage.1.le g.leakage.2
    (by omega : 2*0 ≤ a) hb
  filter_upwards [hw,hx] with l hl hr
  obtain ⟨hi,hh⟩ := hr
  intro ℓ σ y mask hz
  have ht' : depth l ≤ depth l+1 := by omega
  exact hh (room g y mask) (epoch g y mask) hz ht'
    (none_before y g.step mask) hj
    (Frontier.Letter.Physical.TreeLaw.certificate τ Joining.Experiment.Layout.forest_separate
      ht' hκ hu hk hm (tests g ρ.kernel K h₀ ht hl y mask hz hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
