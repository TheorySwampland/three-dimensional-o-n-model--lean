module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control a stress reading between two fixed boxes uniformly over the rounding of its sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball seed_compare)
open Gap (pairing)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X Y : Traction.Remote.Box u g.a} {y : Point 2} {Λ : Table →ₗ[ℝ] ℝ}

def value (g : Grid hν u t) (τ : ℕ → Observable) (π : ℕ → Point 2 → Site)
    (T : Table) (n : ℕ) := pairing ν (g.read π T n) (τ n)

def Controlled (g : Grid hν u t) (τ : ℕ → Observable) (y : Point 2) : Prop :=
  ∃ r > (0:ℝ), ∃ D > (0:ℝ), ∀ {Z : Table} {M : ℝ} {π : ℕ → Point 2 → Site},
    g.Follows π → Z ∈ Clean (ball 0 r) → Priced hν g.F g.p g.Q Z r M →
    ∀ ε > 0, ∀ᶠ n in u, |value g τ π (place y Z) n| ≤ D*(M+ε)

theorem surround (g : Grid hν u t) {X Y : Traction.Remote.Box u g.a}
    (hx : X.point = 0) (hsep : 10*(2*X.size+Y.size) < ‖Y.point‖)
    (hy : Traction.Dual.Free (2*X.size) Y.size Y.point y) (hpos : 0 < X.size) :
    Controlled g (X.placed * Y.placed) y := by
  obtain ⟨r,hr,hm⟩ := Traction.Dual.compact_margin (isCompact_singleton (x := y)) (by simpa using hy)
  obtain ⟨C,hC,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  let D := max 1 (C^3 * (X.bound * Y.bound))
  refine ⟨r,hr,D,lt_max_of_lt_left one_pos,?_⟩
  intro Z M π hπ hZ hp ε hε
  let m := g.mesh hπ hr.le
  let W := Traction.Remote.Box.probe hν m g.large y hr hZ hp hε
  have h₁ : 10*(X.size+Y.size) < dist X.point Y.point := by
    rw [hx,dist_zero_left]
    linarith only [hsep,hpos]
  have h₂ : 10*(X.size+r) < dist X.point y := by
    rw [hx,dist_zero_left]
    linarith only [(hm y rfl).1,hpos]
  have h₃ : 10*(Y.size+r) < dist Y.point y := by rw [dist_comm]; exact (hm y rfl).2
  have hb := Traction.Remote.Box.triple X Y W hc hC h₁ h₂ h₃
  have hpw : W.placed = g.read π (place y Z) :=
    Traction.Remote.Box.probe_placed hν m g.large y hr hZ hp hε
  filter_upwards [hb] with n hn
  have he : value g (X.placed * Y.placed) π (place y Z) n =
      ∫ σ, X.placed n σ * Y.placed n σ * W.placed n σ ∂ν.toMeasure := by
    rw [hpw]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [he]
  change _ ≤ C^3 * (X.bound * Y.bound * (M+ε)) at hn
  rw [← mul_assoc] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (add_nonneg (hp.nonneg g.cluster hr.le) hε.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
end

/-! A fixed-scale canonical reading converges, and a smaller table can use an independent sampling rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball seed_compare)
open Gap (pairing)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X Y : Traction.Remote.Box u g.a} {y : Point 2} {Λ : Table →ₗ[ℝ] ℝ}

variable {τ : ℕ → Observable} {π : ℕ → Point 2 → Site}

theorem value_sub (g : Grid hν u t) {τ : ℕ → Observable} (hτ : ∀ᶠ n in u, IsBoundedObservable (τ n))
    (π : ℕ → Point 2 → Site) (Z W : Table) :
    ∀ᶠ n in u, value g τ π (Z-W) n = value g τ π Z n - value g τ π W n := by
  filter_upwards [hτ] with n hn
  unfold value
  rw [Mixed.Rotate.read_sub,pairing,pairing,pairing]
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (((g.bounded _ _ _).mul hn).integrable ν)
    (((g.bounded _ _ _).mul hn).integrable ν)

theorem canonical {B : ℝ} {hB : 0 ≤ B}
    (hΛ : Traction.Remote.Samples hν (g.mesh g.follows_cell hB) τ u Λ)
    (Z : Table) {C : ℝ} (h : ∀ᶠ n in u, |value g τ g.cell Z n| ≤ C) :
    Tendsto (value g τ g.cell Z) u (𝓝 (Λ Z)) := by
  have he : value g τ g.cell Z = Traction.sampled hν (g.mesh g.follows_cell hB) τ Z := by
    funext n
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [he] at h ⊢
  exact (hΛ.bounded h).1

theorem separate (K : Column g) (hπ : g.Follows π) (i j : Fin 3)
    (y : Point 2) {e : ℝ} (he : 0 < e) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, ∃ χ, g.Follows χ ∧
      value g τ χ (place y (Traction.scaled K.Δ e (K.table i j))) =
        value g τ π (place y (Traction.scaled K.Δ e (K.table i j))) ∧
      value g τ χ (place y (Traction.scaled K.Δ v (K.table i j))) =
        value g τ g.cell (place y (Traction.scaled K.Δ v (K.table i j))) := by
  let Z := Traction.scaled K.Δ e (K.table i j)
  have hZ : Z ∈ Clean (Inner 0 (e*unit)) :=
    Traction.clean_scaled he (Traction.template_clean K.templates i j)
  obtain ⟨V,hV,h⟩ := clean_finite (clean_place y hZ)
  have h₀ : y ∈ (V : Set (Point 2))ᶜ := by
    intro hy
    obtain ⟨x,hx,he⟩ := hV hy
    exact hx.1 (add_right_cancel (he.trans (zero_add y).symm))
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (V.finite_toSet.isClosed.isOpen_compl.mem_nhds h₀)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with v hv
  have hs := Traction.place_ball (v := y)
    (scaled_ball K.templates i j hv.1 (by linarith only [hv.2] : 2*v < d))
  obtain ⟨χ,hχ,ha,hc⟩ := g.combine hπ g.follows_cell h hs
    (Set.disjoint_left.mpr fun _ hn hm => hb hm hn)
  refine ⟨χ,hχ,?_,?_⟩
  · funext n
    unfold value
    rw [ha]
  · funext n
    unfold value
    rw [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
