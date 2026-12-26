module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Profile
import Mathlib.Tactic

/-! Both tests required by the large-magnetization estimates, including
restriction to the family of pendant sites. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Filter LeeYang Moderate.Compare
open Column (mag pair same read)
open Large.Plane (energy)

variable {V E T : Type} [Fintype V] [Fintype E] [Fintype T] {N : ℕ+} {a b : Fin N}
  {hab : a ≠ b} {J : E → ℝ} {g : V → ℝ} {U : (V → Spin N) → ℝ} {t : ℝ}
  (ht : Small t) (h : Easy hab J g U) (u v : E → V)

local notation "H" => energy a u v J g U

include h in
theorem tests : Tests (mean H) a b := by
  refine ⟨first_nonneg h u v, ?_, ?_, fun c hc j => Column.column_sum h u v hc j⟩
  · intro i
    rw [mag, ← mean_magnet h]
    exact LayerBridge.Capacity.mean_le (h.continuous_energy u v) (continuous_magnet u v _)
      fun σ => Column.magnet_le_one a b u v J g σ i
  · intro c hc j
    have he := column h u v hc j
    dsimp only at he
    rw [Column.mean_projection (h.continuous_energy u v),
      Column.mean_spread (h.continuous_energy u v)] at he
    exact he

include ht h in
theorem columns (x : T → V) (d : Upper.Data T)
    (hm : ∀ i, d.x i = mag (mean H) a (x i))
    (hk : ∀ i j, d.K i j = pair (mean H) b (x i) (x j))
    (hb : ∀ i j, d.B i j = same (mean H) a b (x i) (x j))
    (hH : ∀ i j, d.H i j = triple (mean H) a b (x i) (x j)) :
    Upper.Columns d t (Upper.slack t) :=
  (tests h u v).columns ht x d hm hk hb hH

variable [DecidableEq V] (S : Finset V) (σ : V → Spin N)

local notation "L" => read hab H S σ

include h in
theorem look_tests : Tests L a b := by
  refine ⟨look_first_nonneg h u v S σ, ?_, ?_,
    fun c hc j => Column.look_column_sum h u v S σ hc j⟩
  · intro i
    obtain ⟨P,hP,htend⟩ := h.exists_limit u v S σ
    exact le_of_tendsto' (htend _ (continuous_coord i a)) fun n => (tests (hP n) u v).le_one i
  · intro c hc j
    have he := look_column h u v S σ hc j
    dsimp only at he
    rw [Column.look_projection h u v S σ, Column.look_spread h u v S σ] at he
    exact he

include ht h in
theorem look_columns (x : T → V) (d : Upper.Data T)
    (hm : ∀ i, d.x i = mag L a (x i))
    (hk : ∀ i j, d.K i j = pair L b (x i) (x j))
    (hb : ∀ i j, d.B i j = same L a b (x i) (x j))
    (hH : ∀ i j, d.H i j = triple L a b (x i) (x j)) :
    Upper.Columns d t (Upper.slack t) :=
  (look_tests h u v S σ).columns ht x d hm hk hb hH

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
